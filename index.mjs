// SummerChile.cl WhatsApp Web bridge (self-hosted, Baileys).
// Links +56 9 3673 1930 as a WhatsApp Web companion device and lets the SummerChile.cl
// concierge answer 1:1 customer chats (questions, quotes, bookings, voice notes).
import makeWASocket, {
  useMultiFileAuthState,
  fetchLatestBaileysVersion,
  Browsers,
  DisconnectReason,
  downloadMediaMessage,
  normalizeMessageContent,
} from '@whiskeysockets/baileys';
import QRCode from 'qrcode';
import pino from 'pino';
import fs from 'node:fs';
import path from 'node:path';
import http from 'node:http';
import crypto from 'node:crypto';
import zlib from 'node:zlib';
import { fileURLToPath } from 'node:url';

// Cloud-ready copy: data lives next to this file unless DATA_DIR is set (e.g. a Render disk).
const DIR = process.env.DATA_DIR ? path.resolve(process.env.DATA_DIR) : path.dirname(fileURLToPath(import.meta.url));
fs.mkdirSync(DIR, { recursive: true });
const AUTH_DIR = path.join(DIR, 'auth_state');
const STATUS_FILE = path.join(DIR, 'status.json');
const SESSIONS_FILE = path.join(DIR, 'sessions.json');
const PROCESSED_FILE = path.join(DIR, 'processed.json');
const QR_FILE = path.join(DIR, 'qr.png');
const PHONE = '56936731930';
const SITE = 'https://summerchile.cl';
const UA = 'Mozilla/5.0';
const HISTORY_TURNS = 12;

const logger = pino({ level: process.env.BRIDGE_LOG_LEVEL || 'warn' });
const ts = () => new Date().toLocaleString('sv-SE', { timeZone: 'America/Santiago' });
function log(...args) {
  console.log(`[${ts()} CLT]`, ...args);
}

function readJson(file, fallback) {
  try { return JSON.parse(fs.readFileSync(file, 'utf8')); } catch { return fallback; }
}
function writeJsonAtomic(file, data) {
  const tmp = file + '.tmp';
  fs.writeFileSync(tmp, JSON.stringify(data, null, 2));
  fs.renameSync(tmp, file);
}
function writeStatus(patch) {
  const prev = readJson(STATUS_FILE, {});
  const next = { ...prev, ...patch, updatedAt: new Date().toISOString() };
  writeJsonAtomic(STATUS_FILE, next);
  return next;
}


// ---------- remote state backup (Cloudflare) ----------
// Keeps auth_state/, sessions.json and processed.json in a remote store so a Render
// restart or redeploy (ephemeral disk) never loses the WhatsApp pairing.
const STATE_SYNC_URL = process.env.STATE_SYNC_URL || '';
const STATE_SYNC_SECRET = process.env.STATE_SYNC_SECRET || '';
const STATE_SYNC_ENABLED = Boolean(STATE_SYNC_URL && STATE_SYNC_SECRET);
const SYNC_MIN_INTERVAL_MS = 45000;
const BUNDLE_FORMAT = 'summerchile-whatsapp-state-v1';

let syncAllowed = !STATE_SYNC_ENABLED; // becomes true after restore succeeds or remote is empty (404)
let lastSyncAt = 0;
let syncTimer = null;
let syncInFlight = null;
let syncDirty = false;
let restoredRegistered = false;
let remoteStateRestoreDone = false;
let ownPhoneSessionReset = false;
const OUTBOUND_SYNC_DEBOUNCE_MS = 4000;
let outboundSyncTimer = null;

function listFilesRecursive(dir, base = dir) {
  const out = [];
  let entries = [];
  try { entries = fs.readdirSync(dir, { withFileTypes: true }); } catch { return out; }
  for (const e of entries) {
    const full = path.join(dir, e.name);
    if (e.isDirectory()) out.push(...listFilesRecursive(full, base));
    else if (e.isFile()) out.push(path.relative(base, full).split(path.sep).join('/'));
  }
  return out;
}

function localRegistered() {
  const creds = readJson(path.join(AUTH_DIR, 'creds.json'), null);
  return Boolean(creds && creds.registered);
}

function buildBundle() {
  const files = {};
  for (const rel of listFilesRecursive(AUTH_DIR)) {
    if (rel.endsWith('.tmp')) continue;
    try { files['auth_state/' + rel] = fs.readFileSync(path.join(AUTH_DIR, rel)).toString('base64'); } catch {}
  }
  for (const [name, file] of [['sessions.json', SESSIONS_FILE], ['processed.json', PROCESSED_FILE]]) {
    try { if (fs.existsSync(file)) files[name] = fs.readFileSync(file).toString('base64'); } catch {}
  }
  const json = JSON.stringify({ format: BUNDLE_FORMAT, savedAt: new Date().toISOString(), files });
  return zlib.gzipSync(Buffer.from(json, 'utf8'));
}

function safeTarget(rel) {
  if (typeof rel !== 'string' || !rel || rel.includes('\\') || rel.includes('\0')) return null;
  const norm = path.posix.normalize(rel);
  if (norm.startsWith('/') || norm.startsWith('..')) return null;
  if (!(norm.startsWith('auth_state/') || norm === 'sessions.json' || norm === 'processed.json')) return null;
  const full = path.resolve(DIR, norm);
  if (!full.startsWith(path.resolve(DIR) + path.sep)) return null;
  return full;
}

// Minimal tar reader (ustar/GNU) so a gzipped tar bundle can be restored without the tar binary.
function parseTar(buf) {
  const files = {};
  let offset = 0;
  let longName = null;
  while (offset + 512 <= buf.length) {
    const header = buf.subarray(offset, offset + 512);
    if (header.every((b) => b === 0)) break;
    const str = (start, len) => header.subarray(start, start + len).toString('utf8').replace(/\0.*$/s, '');
    let name = str(0, 100);
    const prefix = str(345, 155);
    if (prefix) name = prefix + '/' + name;
    const size = parseInt(str(124, 12).trim() || '0', 8) || 0;
    const type = String.fromCharCode(header[156] || 0);
    const data = buf.subarray(offset + 512, offset + 512 + size);
    offset += 512 + Math.ceil(size / 512) * 512;
    if (type === 'L') { longName = data.toString('utf8').replace(/\0.*$/s, ''); continue; }
    if (longName) { name = longName; longName = null; }
    if (type === '0' || type === '\0' || type === '') {
      files[name.replace(/^\.\//, '')] = Buffer.from(data);
    }
  }
  return files;
}

function decodeBundle(gz) {
  const raw = zlib.gunzipSync(gz);
  const first = raw.subarray(0, 64).toString('utf8').trimStart()[0];
  const files = {};
  if (first === '{') {
    const parsed = JSON.parse(raw.toString('utf8'));
    const map = parsed && parsed.files && typeof parsed.files === 'object' ? parsed.files : parsed;
    for (const [rel, b64] of Object.entries(map || {})) {
      if (typeof b64 === 'string') files[rel.replace(/^\.\//, '')] = Buffer.from(b64, 'base64');
    }
  } else {
    Object.assign(files, parseTar(raw));
  }
  return files;
}

function restoreFiles(files) {
  let restored = 0;
  const authFiles = Object.keys(files).filter((k) => k.replace(/^\.\//, '').startsWith('auth_state/'));
  if (authFiles.length) {
    // Replace local auth_state wholesale so stale keys never mix with the backup.
    fs.rmSync(AUTH_DIR, { recursive: true, force: true });
    fs.mkdirSync(AUTH_DIR, { recursive: true });
  }
  for (const [rel, data] of Object.entries(files)) {
    const target = safeTarget(rel.replace(/^\.\//, ''));
    if (!target) { log('state restore: skipping unexpected path', rel); continue; }
    fs.mkdirSync(path.dirname(target), { recursive: true });
    fs.writeFileSync(target, data);
    restored += 1;
  }
  return restored;
}

async function restoreRemoteState() {
  if (!STATE_SYNC_ENABLED) {
    log('state sync disabled (STATE_SYNC_URL and STATE_SYNC_SECRET not both set); using local disk only');
    return;
  }
  for (let attempt = 1; attempt <= 3; attempt++) {
    try {
      const res = await fetch(STATE_SYNC_URL, {
        method: 'GET',
        headers: { authorization: 'Bearer ' + STATE_SYNC_SECRET, 'user-agent': UA },
        signal: AbortSignal.timeout(30000),
      });
      if (res.status === 404 || res.status === 204) {
        syncAllowed = true;
        log('state restore: no remote backup yet (' + res.status + '); starting from local disk');
        return;
      }
      if (!res.ok) throw new Error('HTTP ' + res.status);
      const buf = Buffer.from(await res.arrayBuffer());
      if (!buf.length) {
        syncAllowed = true;
        log('state restore: remote backup empty; starting from local disk');
        return;
      }
      const files = decodeBundle(buf);
      const count = restoreFiles(files);
      restoredRegistered = localRegistered();
      syncAllowed = true;
      log('state restore: restored ' + count + ' files from remote backup (registered=' + restoredRegistered + ')');
      return;
    } catch (err) {
      log('state restore attempt ' + attempt + ' failed:', err?.message || err);
      if (attempt < 3) await new Promise((r) => setTimeout(r, 3000 * attempt));
    }
  }
  // Could not read the backup: never overwrite it with a fresh, unpaired state.
  syncAllowed = false;
  log('state restore FAILED; remote backups are paused for this run to avoid overwriting the saved pairing');
}

// One-time delete of the stale own-phone Signal session. The marker lives in auth_state
// so the cloud backup keeps later restarts from deleting the rebuilt session.
function resetOwnPhoneSessionOnce() {
  fs.mkdirSync(AUTH_DIR, { recursive: true });
  const marker = path.join(AUTH_DIR, '.own-phone-session-reset-v1');
  if (fs.existsSync(marker)) return;
  for (const name of ['session-48456542461997_1.0.json', 'session-48456542461997_1.0.json.bak']) {
    const file = path.join(AUTH_DIR, name);
    try {
      if (fs.existsSync(file)) fs.unlinkSync(file);
    } catch (err) {
      log('[fix] could not remove', name, err?.message || err);
    }
  }
  fs.writeFileSync(marker, new Date().toISOString());
  ownPhoneSessionReset = true;
  log('[fix] cleared stale own-phone Signal session (48456542461997_1.0) so iPhone echo bubbles re-sync cleanly');
}

function scheduleOutboundStateSync(reason = 'outbound') {
  if (!STATE_SYNC_ENABLED || !syncAllowed || stopped) return;
  syncDirty = true;
  if (outboundSyncTimer) clearTimeout(outboundSyncTimer);
  outboundSyncTimer = setTimeout(() => {
    outboundSyncTimer = null;
    syncStateNow(reason).catch((err) => log('state sync error:', err?.message || err));
  }, OUTBOUND_SYNC_DEBOUNCE_MS);
  outboundSyncTimer.unref?.();
}

function scheduleStateSync(reason) {
  if (!STATE_SYNC_ENABLED || !syncAllowed || stopped) return;
  syncDirty = true;
  if (syncTimer || syncInFlight) return;
  const wait = Math.max(1000, SYNC_MIN_INTERVAL_MS - (Date.now() - lastSyncAt));
  syncTimer = setTimeout(() => {
    syncTimer = null;
    syncStateNow(reason).catch((err) => log('state sync error:', err?.message || err));
  }, wait);
  syncTimer.unref?.();
}

async function syncStateNow(reason, { force = false } = {}) {
  if (!STATE_SYNC_ENABLED) return false;
  if (!syncAllowed) return false; // restore failed earlier: never overwrite the remote backup
  if (syncInFlight) { await syncInFlight.catch(() => {}); }
  if (!syncDirty && !force) return false;
  // Never replace a registered remote backup with an unpaired local state.
  if (restoredRegistered && !localRegistered()) {
    log('state sync skipped: local session is not registered but the backup was');
    syncDirty = false;
    return false;
  }
  syncDirty = false;
  lastSyncAt = Date.now();
  syncInFlight = (async () => {
    const body = buildBundle();
    const res = await fetch(STATE_SYNC_URL, {
      method: 'PUT',
      headers: {
        authorization: 'Bearer ' + STATE_SYNC_SECRET,
        'content-type': 'application/gzip',
        'x-bundle-format': BUNDLE_FORMAT,
        'user-agent': UA,
      },
      body,
      signal: AbortSignal.timeout(30000),
    });
    if (!res.ok) throw new Error('HTTP ' + res.status + ' ' + (await res.text()).slice(0, 150));
    if (localRegistered()) restoredRegistered = true;
    log('state sync ok (' + reason + ', ' + body.length + ' bytes)');
    return true;
  })();
  try {
    return await syncInFlight;
  } catch (err) {
    syncDirty = true;
    log('state sync failed (' + reason + '):', err?.message || err);
    if (!force && !stopped) {
      syncTimer = setTimeout(() => {
        syncTimer = null;
        syncStateNow('retry').catch(() => {});
      }, SYNC_MIN_INTERVAL_MS);
      syncTimer.unref?.();
    }
    return false;
  } finally {
    syncInFlight = null;
    if (syncDirty && !syncTimer && !stopped) scheduleStateSync('pending');
  }
}

// ---------- health server (Render web service + keep-alive pings) ----------
const PORT = Number(process.env.PORT) || 10000;
const bootedAt = Date.now();
let connectedSince = null;

function startHealthServer() {
  const server = http.createServer((req, res) => {
    const url = (req.url || '/').split('?')[0];
    if ((req.method === 'GET' || req.method === 'HEAD') && (url === '/' || url === '/health')) {
      const status = readJson(STATUS_FILE, {}).status || 'starting';
      const body = JSON.stringify({
        ok: true,
        status,
        connectedSince,
        uptimeSec: Math.round((Date.now() - bootedAt) / 1000),
      });
      res.writeHead(200, { 'content-type': 'application/json', 'cache-control': 'no-store' });
      res.end(req.method === 'HEAD' ? undefined : body);
      return;
    }
    if (req.method === 'POST' && url === '/no-followup') {
      handleNoFollowupRequest(req, res).catch((err) => {
        log('[no-followup] endpoint error:', err?.message || err);
        if (!res.headersSent) sendJson(res, 500, { ok: false, error: 'failed' });
        else res.end();
      });
      return;
    }
    if (req.method === 'POST' && url === '/send') {
      handleSendRequest(req, res).catch((err) => {
        log('[send] endpoint error:', err?.message || err);
        if (!res.headersSent) sendJson(res, 500, { ok: false, error: 'send_failed' });
        else res.end();
      });
      return;
    }
    res.writeHead(404, { 'content-type': 'application/json' });
    res.end(JSON.stringify({ ok: false }));
  });
  server.on('error', (err) => log('health server error:', err?.message || err));
  server.listen(PORT, '0.0.0.0', () => log('health server listening on 0.0.0.0:' + PORT));
  return server;
}

// ---------- authenticated manual send (POST /send) ----------
function sendJson(res, status, obj) {
  res.writeHead(status, { 'content-type': 'application/json', 'cache-control': 'no-store' });
  res.end(JSON.stringify(obj));
}

function readRequestBody(req, limit = 64 * 1024) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    let size = 0;
    req.on('data', (chunk) => {
      size += chunk.length;
      if (size > limit) {
        reject(new Error('body_too_large'));
        req.destroy();
        return;
      }
      chunks.push(chunk);
    });
    req.on('end', () => resolve(Buffer.concat(chunks).toString('utf8')));
    req.on('error', reject);
  });
}

function secretMatches(provided) {
  if (!STATE_SYNC_SECRET || typeof provided !== 'string' || !provided) return false;
  const a = Buffer.from(provided);
  const b = Buffer.from(STATE_SYNC_SECRET);
  if (a.length !== b.length) return false;
  return crypto.timingSafeEqual(a, b);
}

// Sessions are keyed by phone (senderKey) when known, otherwise by the chat jid (often @lid).
function findExistingSession(jid) {
  if (sessions[jid] && typeof sessions[jid] === 'object') return sessions[jid];
  const wanted = new Set(idVariants(jid));
  for (const [key, sess] of Object.entries(sessions)) {
    if (!sess || typeof sess !== 'object') continue;
    const variants = [...idVariants(key), ...idVariants(sess.jid), ...idVariants(sess.phone)];
    if (variants.some((v) => wanted.has(v))) return sess;
  }
  return null;
}

async function handleSendRequest(req, res) {
  const header = req.headers['x-wa-sync-secret'];
  const provided = Array.isArray(header) ? header[0] : header;
  if (!secretMatches(provided)) return sendJson(res, 401, { ok: false, error: 'unauthorized' });

  let body;
  try {
    body = JSON.parse(await readRequestBody(req));
  } catch {
    return sendJson(res, 400, { ok: false, error: 'invalid_json' });
  }
  const jid = typeof body?.jid === 'string' ? body.jid.trim() : '';
  const text = typeof body?.text === 'string' ? body.text : '';
  if (!jid || !text.trim()) return sendJson(res, 400, { ok: false, error: 'jid_and_text_required' });
  if (!isDirectJid(jid)) return sendJson(res, 400, { ok: false, error: 'invalid_jid' });

  const sock = currentSock;
  if (!sock || !linkOpen) return sendJson(res, 503, { ok: false, error: 'not_connected' });

  let sent;
  try {
    // Same path as bot replies: registers the id in sentByBotIds (no human-takeover pause)
    // and schedules the outbound state sync (Signal ratchet) to Cloudflare KV.
    sent = await sendBotMessage(sock, jid, { text, linkPreview: null });
  } catch (err) {
    log('[send] manual send failed to ' + jid + ':', err?.message || err);
    return sendJson(res, 502, { ok: false, error: 'send_failed' });
  }
  const session = findExistingSession(jid);
  if (session) {
    pushHistory(session, 'assistant', text);
    saveSessions();
  }
  log('[send] manual message sent to ' + jid + ' id=' + (sent?.key?.id || '?') + (session ? ' (history updated)' : ' (no session in memory)'));
  return sendJson(res, 200, { ok: true, id: sent?.key?.id || null });
}

// POST /no-followup { phones: ["56912345678", ...] } with header x-wa-sync-secret.
// Adds the numbers to the persisted noFollowup list and cancels any pending automatic follow-up for them.
async function handleNoFollowupRequest(req, res) {
  const header = req.headers['x-wa-sync-secret'];
  const provided = Array.isArray(header) ? header[0] : header;
  if (!secretMatches(provided)) return sendJson(res, 401, { ok: false, error: 'unauthorized' });
  let body;
  try { body = JSON.parse(await readRequestBody(req)); } catch { return sendJson(res, 400, { ok: false, error: 'invalid_json' }); }
  const phones = (Array.isArray(body?.phones) ? body.phones : [body?.phone]).map((p) => String(p || '').replace(/\D/g, '')).filter((p) => p.length >= 8);
  if (!phones.length) return sendJson(res, 400, { ok: false, error: 'phones_required' });
  const list = noFollowupList();
  const store = followupStore();
  const cancelled = [];
  for (const phone of phones) {
    list[phone] = { at: new Date().toISOString(), reason: typeof body?.reason === 'string' ? body.reason.slice(0, 200) : '' };
    const wanted = new Set(idVariants(phone));
    for (const [senderKey, item] of Object.entries(store)) {
      if (!item || typeof item !== 'object') continue;
      const sess = sessions[senderKey] || {};
      const variants = [senderKey, sess.phone, sess.jid, item.pending?.jid].filter(Boolean).flatMap((v) => idVariants(v));
      if (!variants.some((v) => wanted.has(v))) continue;
      if (item.pending) {
        item.sentKeys = [...(item.sentKeys || []), item.pending.key];
        delete item.pending;
        cancelled.push(senderKey);
      }
    }
  }
  saveSessions();
  log('[no-followup] added ' + phones.join(',') + (cancelled.length ? '; cancelled pending for ' + cancelled.join(',') : ''));
  return sendJson(res, 200, { ok: true, added: phones, cancelled });
}

// ---------- persistence ----------
// Loaded after the remote state restore (see boot()), so these are filled in loadPersistedState().
let sessions = {}; // { [senderKey]: { phone, name, locale, history, humanPausedUntil? } }
let pausedChats = {}; // { [jid|phone|senderKey]: epoch ms }
let processed = new Set();
const sentByBotIds = new Set();
const outboundInFlightJids = new Set();
const SENT_BY_BOT_MAX = 1000;
const HUMAN_PAUSE_MS = 24 * 60 * 60 * 1000;
const LEAD_PAUSE_UNTIL = Date.parse('2026-12-30T03:00:00Z');
const LEAD_PAUSE_IDS = new Set(['56996911174', '83628130316301']);

function loadPersistedState() {
  const raw = readJson(SESSIONS_FILE, {});
  const storedPauses = raw && raw.pausedChats && typeof raw.pausedChats === 'object' && !Array.isArray(raw.pausedChats)
    ? raw.pausedChats
    : {};
  sessions = raw && typeof raw === 'object' ? { ...raw } : {};
  delete sessions.pausedChats;
  pausedChats = { ...storedPauses };
  const now = Date.now();
  for (const [key, until] of Object.entries(pausedChats)) {
    if (!(Number(until) > now)) delete pausedChats[key];
  }
  for (const [key, sess] of Object.entries(sessions)) {
    if (!sess || typeof sess !== 'object') continue;
    const until = Number(sess.humanPausedUntil || 0);
    if (until > now) pausedChats[key] = Math.max(Number(pausedChats[key] || 0), until);
    else if (sess.humanPausedUntil) delete sess.humanPausedUntil;
  }
  processed = new Set(readJson(PROCESSED_FILE, []));
  prunePendingFollowUps("restart");
}

// After loading state (disk or remote backup), drop pending automatic follow-ups that must not be sent.
function prunePendingFollowUps(why) {
  const store = sessions[FOLLOWUPS_KEY];
  if (!store || typeof store !== "object") return;
  for (const [senderKey, item] of Object.entries(store)) {
    if (!item || !item.pending) continue;
    const blocked = followUpBlockReason(senderKey, item.pending);
    if (!blocked) continue;
    item.sentKeys = [...(item.sentKeys || []), item.pending.key];
    delete item.pending;
    log("[followup] dropped pending after " + why + " for " + senderKey + ": " + blocked);
  }
}
function saveSessions() {
  writeJsonAtomic(SESSIONS_FILE, { ...sessions, pausedChats });
  scheduleStateSync('sessions');
}
function saveProcessed() { writeJsonAtomic(PROCESSED_FILE, [...processed].slice(-2000)); scheduleStateSync('processed'); }
function rememberProcessed(id) {
  processed.add(id);
  if (processed.size > 2500) {
    const keep = [...processed].slice(-2000);
    processed.clear();
    keep.forEach((k) => processed.add(k));
  }
  saveProcessed();
}

function rememberSentByBot(id) {
  if (!id) return;
  sentByBotIds.add(id);
  while (sentByBotIds.size > SENT_BY_BOT_MAX) sentByBotIds.delete(sentByBotIds.values().next().value);
}

async function sendBotMessage(sock, jid, content, options) {
  outboundInFlightJids.add(jid);
  try {
    const sent = await sock.sendMessage(jid, content, options);
    if (sent?.key?.id) rememberSentByBot(sent.key.id);
    scheduleOutboundStateSync('outbound');
    return sent;
  } finally {
    outboundInFlightJids.delete(jid);
  }
}

function idVariants(value) {
  if (!value) return [];
  const raw = String(value).trim();
  if (!raw) return [];
  const user = raw.split('@')[0].split(':')[0];
  const digits = user.replace(/\D/g, '');
  return [...new Set([raw, user, digits].filter(Boolean))];
}

function envPausedIds() {
  return new Set(
    String(process.env.PAUSED_PHONES || '')
      .split(',')
      .flatMap((part) => idVariants(part)),
  );
}

function isChatPaused({ remoteJid, remoteJidAlt, senderKey, phone }) {
  const now = Date.now();
  const variants = [remoteJid, remoteJidAlt, senderKey, phone].flatMap((value) => idVariants(value));
  if (!variants.length) return false;
  const wanted = new Set(variants);
  const matches = (value) => idVariants(value).some((part) => wanted.has(part));
  for (const [key, until] of Object.entries(pausedChats)) {
    if (Number(until) > now && matches(key)) return true;
  }
  for (const [key, sess] of Object.entries(sessions)) {
    if (!sess || typeof sess !== 'object') continue;
    if (!(Number(sess.humanPausedUntil || 0) > now)) continue;
    if (matches(key) || matches(sess.phone) || matches(sess.jid)) return true;
  }
  if (now < LEAD_PAUSE_UNTIL && variants.some((key) => LEAD_PAUSE_IDS.has(key))) return true;
  const envIds = envPausedIds();
  return variants.some((key) => envIds.has(key));
}

function messageHasRealContent(msg) {
  const content = normalizeMessageContent(msg?.message);
  if (!content) return false;
  if (content.protocolMessage || content.reactionMessage || content.senderKeyDistributionMessage || content.pollUpdateMessage) return false;
  const text = extractText(content);
  const hasMedia = Boolean(
    content.audioMessage || content.imageMessage || content.videoMessage || content.documentMessage
    || content.stickerMessage || content.locationMessage || content.contactMessage,
  );
  return Boolean(text || hasMedia);
}

function noteHumanTakeover(msg) {
  const remoteJid = msg.key?.remoteJid || '';
  const remoteJidAlt = msg.key?.remoteJidAlt || '';
  const phone = senderPhone(msg);
  const senderKey = phone || remoteJid;
  const until = Date.now() + HUMAN_PAUSE_MS;
  const keys = [...new Set([remoteJid, remoteJidAlt, senderKey, phone].filter(Boolean))];
  for (const key of keys) pausedChats[key] = until;
  const session = (sessions[senderKey] ||= { phone: phone || null, jid: remoteJid, name: msg.pushName || '', history: [], locale: 'es' });
  session.humanPausedUntil = until;
  if (phone) session.phone = phone;
  if (remoteJid) session.jid = remoteJid;
  for (const [key, sess] of Object.entries(sessions)) {
    if (!sess || typeof sess !== 'object') continue;
    const sessPhone = sess.phone || '';
    const sessJid = sess.jid || '';
    if (keys.includes(key) || (phone && sessPhone === phone) || (remoteJid && sessJid === remoteJid) || (remoteJidAlt && sessJid === remoteJidAlt)) {
      sess.humanPausedUntil = until;
    }
  }
  saveSessions();
  log(`[takeover] manual owner reply in ${remoteJid}; bot paused for 24h`);
}

function handleOwnerFromMe(msg, source) {
  const jid = msg.key?.remoteJid || '';
  const alt = msg.key?.remoteJidAlt || '';
  const skip = (reason) => { if (source === 'append') log(`append message from ${jid || 'unknown'} skipped: ${reason}`); };
  const botEcho = (msg.key?.id && sentByBotIds.has(msg.key.id)) || outboundInFlightJids.has(jid) || (alt && outboundInFlightJids.has(alt));
  if (botEcho) { skip('fromMe:bot'); return; }
  if (!messageHasRealContent(msg)) { skip('fromMe'); return; }
  noteHumanTakeover(msg);
}

// ---------- SummerChile.cl concierge ----------
async function postJson(url, body, timeoutMs = 45000) {
  const res = await fetch(url, {
    method: 'POST',
    headers: { 'content-type': 'application/json', 'user-agent': UA, accept: 'application/json' },
    body: JSON.stringify(body),
    signal: AbortSignal.timeout(timeoutMs),
  });
  const text = await res.text();
  if (!res.ok) throw new Error(`HTTP ${res.status} from ${url}: ${text.slice(0, 200)}`);
  return text;
}

function decodeXml(s) {
  return s.replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/&apos;/g, "'").replace(/&amp;/g, '&');
}

/**
 * Ask the SummerChile.cl WhatsApp concierge (/api/whatsapp/webhook, Twilio-style form mode).
 * This is the same engine the site uses for WhatsApp: it keeps a per-phone session server-side and
 * can quote and register bookings (asks for name + email, then creates the reservation).
 */
export async function askWhatsAppConcierge({ phone, text, id }) {
  const form = new URLSearchParams();
  form.set('From', `whatsapp:+${phone}`);
  form.set('Body', text || '');
  if (id) form.set('MessageSid', id);
  const res = await fetch(`${SITE}/api/whatsapp/webhook`, {
    method: 'POST',
    headers: { 'content-type': 'application/x-www-form-urlencoded', 'user-agent': UA, accept: 'application/json' },
    body: form.toString(),
    signal: AbortSignal.timeout(45000),
  });
  const xml = await res.text();
  if (!res.ok) throw new Error(`HTTP ${res.status} from webhook: ${xml.slice(0, 200)}`);
  const trimmed = xml.trim();
  if (trimmed.startsWith('{')) {
    let data = {};
    try { data = JSON.parse(trimmed); } catch { data = {}; }
    const images = (Array.isArray(data.images) ? data.images : [])
      .filter((img) => img && typeof img.url === 'string' && /^https:\/\//i.test(img.url))
      .slice(0, 4)
      .map((img) => ({ url: img.url, caption: img.caption ? String(img.caption) : undefined }));
    return { reply: String(data.reply || '').trim(), images };
  }
  const m = xml.match(/<Message>([\s\S]*?)<\/Message>/);
  return { reply: m ? decodeXml(m[1]).trim() : '', images: [] };
}

/** Ask the website concierge (/api/assistant). Body: { message, locale, history:[{role,content}] } -> { locale, reply, cards } */
export async function askAssistant({ message, history = [], locale = 'es' }) {
  const raw = await postJson(`${SITE}/api/assistant`, {
    message,
    locale,
    history: history.slice(-HISTORY_TURNS).map(({ role, content }) => ({ role, content })),
  });
  const data = JSON.parse(raw);
  let reply = String(data.reply || '').trim();
  const links = (Array.isArray(data.cards) ? data.cards : [])
    .filter((c) => c && c.href && c.title)
    .slice(0, 3)
    .map((c) => `• ${c.title}: ${SITE}${c.href}`);
  if (links.length && !links.some((l) => reply.includes(l.split(': ')[1]))) {
    reply += `\n\n${links.join('\n')}`;
  }
  return { reply, locale: data.locale || locale, cards: data.cards || [] };
}


// WA-PHOTO-SEND: send up to 4 property photos returned by the concierge, after the text reply.
async function sendPropertyPhotos(sock, jid, images, senderKey) {
  const list = (Array.isArray(images) ? images : []).filter((img) => img && img.url).slice(0, 4);
  if (!list.length) return 0;
  let sent = 0;
  for (const img of list) {
    try {
      const res = await fetch(img.url, { signal: AbortSignal.timeout(10000), headers: { 'user-agent': UA } });
      if (!res.ok) throw new Error(`HTTP ${res.status}`);
      const contentType = (res.headers.get('content-type') || '').split(';')[0].trim();
      if (contentType && !contentType.startsWith('image/')) throw new Error(`not an image: ${contentType}`);
      const buf = Buffer.from(await res.arrayBuffer());
      if (!buf.length) throw new Error('empty image');
      await sendBotMessage(sock, jid, { image: buf, mimetype: contentType || 'image/jpeg', caption: img.caption || undefined });
      sent++;
    } catch (err) {
      log(`photo send failed for ${senderKey} (${img.url}):`, err?.message || err);
    }
    await sleep(900);
  }
  log(`sent ${sent} photos to ${senderKey}`);
  return sent;
}

async function getConciergeReply({ phone, text, id, session }) {
  try {
    const got = await askWhatsAppConcierge({ phone, text, id });
    const reply = typeof got === 'string' ? got : String(got?.reply || '');
    if (reply) return { reply, images: Array.isArray(got?.images) ? got.images : [], via: 'whatsapp-concierge' };
    log('WhatsApp concierge returned empty reply, falling back to /api/assistant');
  } catch (err) {
    log('WhatsApp concierge error, falling back to /api/assistant:', err?.message || err);
  }
  const out = await askAssistant({ message: text, history: session.history, locale: session.locale || 'es' });
  session.locale = out.locale;
  return { reply: out.reply, via: 'assistant' };
}

// ---------- voice notes (remote transcription, no local Python/ffmpeg) ----------
const TRANSCRIBE_URL = process.env.TRANSCRIBE_URL || '';

function pickTranscript(data) {
  if (!data || typeof data !== 'object') return { text: '', language: undefined };
  const candidates = [data, data.result, data.results, data.transcription].filter((c) => c && typeof c === 'object');
  for (const c of candidates) {
    const text = c.text ?? c.transcript ?? c.transcription;
    if (typeof text === 'string' && text.trim()) {
      return { text: text.trim(), language: c.language || c.transcription_info?.language || data.language };
    }
  }
  return { text: '', language: undefined, error: typeof data.error === 'string' ? data.error : undefined };
}

/** POST the raw audio bytes to TRANSCRIBE_URL (Cloudflare Workers AI Whisper proxy). */
async function transcribeRemote(buffer, mimetype) {
  if (!TRANSCRIBE_URL) return { text: '', error: 'TRANSCRIBE_URL not set' };
  try {
    const headers = { 'content-type': mimetype || 'audio/ogg', 'user-agent': UA, accept: 'application/json' };
    if (STATE_SYNC_SECRET) headers.authorization = `Bearer ${STATE_SYNC_SECRET}`;
    const res = await fetch(TRANSCRIBE_URL, {
      method: 'POST',
      headers,
      body: buffer,
      signal: AbortSignal.timeout(90000),
    });
    const raw = await res.text();
    if (!res.ok) return { text: '', error: `transcribe HTTP ${res.status}: ${raw.slice(0, 200)}` };
    try { return pickTranscript(JSON.parse(raw)); }
    catch { return raw.trim() ? { text: raw.trim() } : { text: '', error: 'empty transcription response' }; }
  } catch (err) {
    return { text: '', error: String(err?.message || err).slice(0, 200) };
  }
}

async function handleVoiceNote(sock, msg) {
  const buffer = await downloadMediaMessage(msg, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage });
  const mimetype = normalizeMessageContent(msg.message)?.audioMessage?.mimetype || 'audio/ogg';
  return transcribeRemote(buffer, mimetype);
}

// ---------- message helpers ----------
function extractText(content) {
  if (!content) return '';
  return (
    content.conversation ||
    content.extendedTextMessage?.text ||
    content.imageMessage?.caption ||
    content.videoMessage?.caption ||
    content.documentMessage?.caption ||
    content.buttonsResponseMessage?.selectedDisplayText ||
    content.listResponseMessage?.title ||
    content.templateButtonReplyMessage?.selectedDisplayText ||
    ''
  ).trim();
}

function isIgnoredJid(jid) {
  if (!jid) return true;
  return jid === 'status@broadcast' || jid.endsWith('@broadcast') || jid.endsWith('@newsletter') || jid.endsWith('@g.us');
}
function isDirectJid(jid) {
  return Boolean(jid) && (jid.endsWith('@s.whatsapp.net') || jid.endsWith('@lid'));
}

function senderPhone(msg) {
  const jid = msg.key.remoteJid || '';
  const alt = msg.key.remoteJidAlt || '';
  const pnJid = jid.endsWith('@s.whatsapp.net') ? jid : alt.endsWith('@s.whatsapp.net') ? alt : '';
  if (pnJid) return pnJid.split('@')[0].split(':')[0].replace(/\D/g, '');
  return '';
}

function pushHistory(session, role, content) {
  session.history = [...(session.history || []), { role, content: String(content).slice(0, 1000), at: new Date().toISOString() }]
    .slice(-HISTORY_TURNS);
}

const senderQueues = new Map();
function enqueue(key, fn) {
  const prev = senderQueues.get(key) || Promise.resolve();
  const next = prev.then(fn, fn).catch((err) => log('queue error:', err?.message || err));
  senderQueues.set(key, next.finally(() => { if (senderQueues.get(key) === next) senderQueues.delete(key); }));
  return next;
}

const recentBySender = new Map(); // simple flood guard
function tooFast(key) {
  const now = Date.now();
  const arr = (recentBySender.get(key) || []).filter((t) => now - t < 60000);
  arr.push(now);
  recentBySender.set(key, arr);
  return arr.length > 12;
}

// ---------- incoming burst debounce + natural typing pause ----------
// Guests often split one thought into several quick messages ("Hola" / "busco en Viña" / "del 31 al 2").
// Buffer messages per sender for a short quiet window (reset on each new message, capped at 15 s)
// and answer all of them together with ONE reply.
const BURST_QUIET_MS = 5500;
const BURST_MAX_MS = 15000;
const bursts = new Map(); // senderKey -> { sock, jid, senderKey, session, items: [], firstAt, timer }
const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));
function typingPauseMs(text) {
  const len = String(text || '').length;
  return Math.round(Math.min(6000, Math.max(3000, 3000 + len * 4)));
}

function bufferBurst(item) {
  const key = item.senderKey;
  let burst = bursts.get(key);
  if (!burst) {
    burst = { sock: item.sock, jid: item.jid, remoteJidAlt: item.remoteJidAlt || '', senderKey: key, session: item.session, items: [], firstAt: Date.now(), timer: null };
    bursts.set(key, burst);
  }
  burst.sock = item.sock;
  burst.jid = item.jid;
  burst.remoteJidAlt = item.remoteJidAlt || burst.remoteJidAlt || '';
  burst.session = item.session;
  burst.items.push(item);
  if (burst.timer) clearTimeout(burst.timer);
  const elapsed = Date.now() - burst.firstAt;
  const wait = Math.max(0, Math.min(BURST_QUIET_MS, BURST_MAX_MS - elapsed));
  burst.timer = setTimeout(() => flushBurst(key), wait);
  item.sock.sendPresenceUpdate('composing', item.jid).catch(() => {});
}

function flushBurst(key) {
  const burst = bursts.get(key);
  if (!burst) return;
  bursts.delete(key);
  if (burst.timer) clearTimeout(burst.timer);
  enqueue(key, () => answerBurst(burst)).catch((err) => log('burst error:', err?.message || err));
}


// ---------- GB3: quote follow-up + Carlos alert log ----------
// GB3 follow-up helpers (pure, testable)
const FOLLOWUP_DELAY_MS = 20 * 60 * 1000;

function chileParts(date = new Date()) {
  const parts = new Intl.DateTimeFormat("en-CA", {
    timeZone: "America/Santiago",
    year: "numeric", month: "2-digit", day: "2-digit",
    hour: "2-digit", minute: "2-digit", hourCycle: "h23",
  }).formatToParts(date);
  const get = (t) => Number(parts.find((p) => p.type === t)?.value);
  return { year: get("year"), month: get("month"), day: get("day"), hour: get("hour"), minute: get("minute") };
}

function inQuietHours(date = new Date()) {
  const h = chileParts(date).hour;
  return h >= 23 || h < 8;
}

/** If the due time falls between 23:00 and 08:00 Chile time, move it to 08:00 Chile time. */
function adjustForQuietHours(dueMs) {
  const d = new Date(dueMs);
  if (!inQuietHours(d)) return dueMs;
  const p = chileParts(d);
  // Search forward minute by minute up to 10h for 08:00. Cheap and DST-safe.
  for (let add = 0; add <= 10 * 60; add++) {
    const cand = dueMs + add * 60 * 1000;
    const c = chileParts(new Date(cand));
    if (c.hour === 8 && c.minute === 0) return cand;
  }
  return dueMs;
}

function quoteKeyFromReply(reply) {
  const text = String(reply || "");
  if (!/\$\s?\d/.test(text)) return "";
  if (!/(total|noche|estad[ií]a|abono)/i.test(text)) return "";
  const prices = [...text.matchAll(/\$\s?[\d.]{4,}/g)].map((m) => m[0].replace(/\s/g, ""));
  const dates = [...text.matchAll(/\b\d{1,2}\s+de\s+[a-záéíóú]+|\b\d{4}-\d{2}-\d{2}\b/gi)].map((m) => m[0].toLowerCase());
  return (dates.slice(0, 4).join(",") + "|" + prices.slice(0, 4).join(",")).slice(0, 180);
}

function guestDeclined(text) {
  return /\b(no me sirve|no nos sirve|no,? gracias|gracias,? no|muy caro|ya reserv[eé]|ya reservamos|ya agend[eé]|ya agendamos|ya arrend[eé]|ya arrendamos|no estoy interesad|por el momento no|por ahora no|no voy a reservar|no vamos a reservar)/i.test(String(text || ""));
}

// Guest asks for a phone call or to talk with a person: a human follows up, not the automatic message.
function guestWantsHuman(text) {
  return /(que me llame|ll[aá]mame|ll[aá]meme|ll[aá]menme|me (pueden|puede|podr[ií]an) llamar|quiero (una )?llamada|prefiero (una )?llamada|hablar con (una persona|un asesor|una asesora|alguien|un humano|un ejecutivo|una ejecutiva)|atenci[oó]n humana)/i.test(String(text || ""));
}

// Numbers that must never get the automatic follow-up. Persisted in sessions.json under "__noFollowup".
const NO_FOLLOWUP_KEY = "__noFollowup";
function noFollowupList() {
  if (!sessions[NO_FOLLOWUP_KEY] || typeof sessions[NO_FOLLOWUP_KEY] !== "object" || Array.isArray(sessions[NO_FOLLOWUP_KEY])) sessions[NO_FOLLOWUP_KEY] = {};
  return sessions[NO_FOLLOWUP_KEY];
}
function isNoFollowup(senderKey, session) {
  const list = noFollowupList();
  const keys = [senderKey, session?.phone, session?.jid].filter(Boolean).flatMap((v) => idVariants(v));
  for (const stored of Object.keys(list)) {
    const variants = idVariants(stored);
    if (keys.some((k) => variants.includes(k))) return true;
  }
  return false;
}
// Reason to drop a pending follow-up, or "" if it may be sent.
function followUpBlockReason(senderKey, pending) {
  if (senderKey === NO_FOLLOWUP_KEY) return "clave interna";
  const session = sessions[senderKey] || {};
  if (isNoFollowup(senderKey, session)) return "número en lista noFollowup";
  const history = Array.isArray(session.history) ? session.history : [];
  const quotedAt = Number(pending?.quotedAt || 0);
  for (const m of history) {
    if (!m || m.role !== "user") continue;
    const t = String(m.content || "");
    if (guestDeclined(t)) return "el huésped declinó: " + t.slice(0, 60);
    if (guestWantsHuman(t)) return "el huésped pidió llamada o hablar con una persona: " + t.slice(0, 60);
    const at = Date.parse(m.at || "");
    if (quotedAt && Number.isFinite(at) && at > quotedAt) return "el huésped escribió después de la cotización";
  }
  // If the last message in the chat is from the guest, the bot has not answered yet or the guest is active.
  const last = history[history.length - 1];
  if (last && last.role === "user") return "el último mensaje es del huésped";
  return "";
}

function buildFollowUpText(name, reply) {
  const who = name && !/^[+\d\s.]+$/.test(name) && name.length < 28 ? name.split(/\s+/)[0] : "";
  const hello = who ? "Hola " + who + ", " : "Hola, ";
  const total = (String(reply || "").match(/total[^$\n]{0,40}(\$\s?[\d.]+\s*(?:CLP)?)/i) || [])[1];
  const priceBit = total ? " La cotización de " + total.trim() + " sigue disponible por ahora." : "";
  return hello + "le escribo para saber si desea asegurar las fechas que cotizamos." + priceBit + " Las fechas no quedan garantizadas hasta recibir el abono del 50%, porque otro huésped podría reservar primero. Si desea avanzar, le confirmo los pasos por aquí mismo.";
}

const FOLLOWUPS_KEY = "__followups";
function followupStore() {
  if (!sessions[FOLLOWUPS_KEY] || typeof sessions[FOLLOWUPS_KEY] !== "object") sessions[FOLLOWUPS_KEY] = {};
  return sessions[FOLLOWUPS_KEY];
}
function noteQuoteForFollowUp(senderKey, jid, session, reply, guestText) {
  if (!senderKey || senderKey === FOLLOWUPS_KEY) return;
  const key = quoteKeyFromReply(reply);
  const store = followupStore();
  const prev = store[senderKey] || { sentKeys: [] };
  if (isNoFollowup(senderKey, session) || guestWantsHuman(guestText) || followUpBlockReason(senderKey, { quotedAt: Date.now() })) {
    if (prev.pending) { delete prev.pending; store[senderKey] = prev; saveSessions(); }
    return;
  }
  if (guestDeclined(guestText)) {
    if (prev.pending) { delete prev.pending; store[senderKey] = prev; saveSessions(); }
    return;
  }
  if (!key) return;
  if ((prev.sentKeys || []).includes(key)) return;
  const due = adjustForQuietHours(Date.now() + FOLLOWUP_DELAY_MS);
  prev.pending = { key, due, jid, reply: String(reply || "").slice(0, 500), name: session?.name || "", quotedAt: Date.now() };
  prev.sentKeys = prev.sentKeys || [];
  store[senderKey] = prev;
  saveSessions();
  log("[followup] scheduled for " + senderKey + " at " + new Date(due).toISOString());
}
function cancelFollowUpOnGuestMessage(senderKey) {
  const store = followupStore();
  const prev = store[senderKey];
  if (prev && prev.pending) {
    delete prev.pending;
    store[senderKey] = prev;
    saveSessions();
  }
}
function noteTrustAlert(senderKey, session, text) {
  if (!/estaf|confiable|es real|desconf|fome la estafa/i.test(String(text || ""))) return;
  log("[ALERTA CARLOS] Desconfianza o miedo a estafa. Chat +" + String(session?.phone || senderKey) + " (" + (session?.name || "sin nombre") + "). Mensaje: " + String(text || "").replace(/\s+/g, " ").slice(0, 220) + ". Ofrecer llamada breve o nota de voz de Carlos.");
}
async function runDueFollowUps() {
  if (!currentSock || !linkOpen) return;
  const store = followupStore();
  const now = Date.now();
  for (const [senderKey, item] of Object.entries(store)) {
    const pending = item && item.pending;
    if (!pending || pending.due > now) continue;
    if (inQuietHours(new Date(now))) {
      pending.due = adjustForQuietHours(now);
      continue;
    }
    const session = sessions[senderKey] || {};
    const blocked = followUpBlockReason(senderKey, pending);
    if (blocked) {
      log("[followup] cancelled for " + senderKey + ": " + blocked);
      item.sentKeys = [...(item.sentKeys || []), pending.key];
      delete item.pending;
      continue;
    }
    if (isChatPaused({ remoteJid: pending.jid, remoteJidAlt: "", senderKey, phone: session.phone || "" })) {
      log("[followup] skipped, human takeover active for " + senderKey);
      item.sentKeys = [...(item.sentKeys || []), pending.key];
      delete item.pending;
      continue;
    }
    if ((item.sentKeys || []).includes(pending.key)) { delete item.pending; continue; }
    const text = buildFollowUpText(pending.name || session.name || "", pending.reply || "");
    try {
      await sendBotMessage(currentSock, pending.jid, { text, linkPreview: null });
      item.sentKeys = [...(item.sentKeys || []), pending.key];
      delete item.pending;
      pushHistory(session, "assistant", text);
      sessions[senderKey] = session;
      log("[followup] sent once to " + senderKey + ": " + text.slice(0, 120));
    } catch (err) {
      log("[followup] send failed for " + senderKey + ": " + (err?.message || err));
      pending.due = now + 5 * 60 * 1000;
    }
  }
  saveSessions();
}
setInterval(() => { runDueFollowUps().catch((err) => log("[followup] loop error:", err?.message || err)); }, 60 * 1000);

async function answerBurst(burst) {
  const sock = (currentSock && linkOpen) ? currentSock : burst.sock;
  const { jid, senderKey, session } = burst;
  const items = burst.items;
  const pausedIds = () => isChatPaused({ remoteJid: jid, remoteJidAlt: burst.remoteJidAlt || '', senderKey, phone: session?.phone || '' });
  try {
    if (pausedIds()) {
      log(`[takeover] skipping auto-reply for ${senderKey || jid} (human takeover active)`);
      return;
    }
    if (tooFast(senderKey)) { log(`rate limit: skipping burst from ${senderKey}`); return; }
    const texts = [];
    let mediaOnly = false;
    let voiceFailed = false;
    for (const it of items) {
      if (it.isVoice) {
        if (it.transcriptFailed || !it.text) voiceFailed = true;
        else texts.push(`[nota de voz] ${it.text}`);
      } else if (it.isOtherMedia) {
        mediaOnly = true;
      } else if (it.text) {
        texts.push(it.text);
      }
    }
    const text = texts.join('\n');
    if (items.length > 1) log(`burst from ${senderKey}: combined ${items.length} messages -> "${text.slice(0, 120).replace(/\n/g, ' | ')}"`);

    let reply = '';
    let via = '';
    let outImages = [];
    if (text) {
      pushHistory(session, 'user', text);
      const phone = session.phone || '';
      const serverPhone = phone || `lid${jid.split('@')[0].replace(/\D/g, '')}`;
      const out = await getConciergeReply({ phone: serverPhone, text, id: `bridge-${items[items.length - 1].id}`, session });
      reply = out.reply;
      via = out.via;
      outImages = Array.isArray(out.images) ? out.images : [];
    } else if (voiceFailed) {
      reply = 'Recibí su nota de voz, pero no pude transcribirla en este momento. Con mucho gusto le ayudo si me escribe el destino, las fechas y cuántas personas viajan. Quedo atento a cualquier otra consulta.';
      via = 'local-fallback';
      pushHistory(session, 'user', '[nota de voz]');
    } else if (mediaOnly) {
      reply = 'Recibí su archivo adjunto, muchas gracias. Si es un comprobante de transferencia para confirmar su reserva, indíqueme por favor su nombre y las fechas para validarlo y enviarle su código de confirmación; si es una consulta nueva, cuénteme el destino, las fechas y cuántas personas viajan.';
      via = 'local-media';
      pushHistory(session, 'user', '[archivo adjunto]');
    } else {
      log('ignoring burst with no text from', senderKey);
      return;
    }

    if (!reply) {
      reply = 'Gracias por escribir a SummerChile.cl. Con mucho gusto le ayudo con arriendos, tours y reservas. ¿Qué destino o fechas está buscando?';
      via = via || 'local-default';
    }
    // Natural human pause: show typing, wait 3-6 s scaled to reply length, then send.
    const pause = typingPauseMs(reply);
    await sock.sendPresenceUpdate('composing', jid).catch(() => {});
    await sleep(pause);
    await sock.sendPresenceUpdate('paused', jid).catch(() => {});
    const sendSock = (currentSock && linkOpen) ? currentSock : sock;
    saveSessions();
    if (pausedIds()) {
      log(`[takeover] skipping auto-reply for ${senderKey || jid} (human takeover active)`);
      return;
    }
    try {
      await sendBotMessage(sendSock, jid, { text: reply, linkPreview: null }, { quoted: undefined });
    } catch (sendErr) {
      pendingReplies.set(senderKey, { jid, senderKey, reply, text, via, images: outImages, at: Date.now() });
      savePendingReplies();
      log(`send failed for ${senderKey} (${sendErr?.message || sendErr}); reply kept as pending: in="${String(text).slice(0, 120).replace(/\n/g, ' | ')}"`);
      return;
    }
    pushHistory(session, 'assistant', reply);
    saveSessions();
    if (Array.isArray(outImages) && outImages.length) {
      await sendPropertyPhotos((currentSock && linkOpen) ? currentSock : sock, jid, outImages, senderKey);
    }
    log(`replied to ${senderKey} via ${via} (typing pause ${pause} ms): in="${String(text).slice(0, 80).replace(/\n/g, ' | ')}" out="${reply.slice(0, 100)}"`);
    noteQuoteForFollowUp(senderKey, jid, session, reply, text);
  } catch (err) {
    log(`failed to answer ${senderKey}:`, err?.message || err);
    try {
      if (!pausedIds()) await sendBotMessage(sock, jid, { text: 'Disculpe, tuvimos un inconveniente momentáneo. Por favor, vuelva a enviar su mensaje en unos instantes. Quedo atento.', linkPreview: null });
    } catch {}
  } finally {
    await sock.sendPresenceUpdate('paused', jid).catch(() => {});
  }
}

// Replies generated while the WhatsApp socket was down are kept and delivered after reconnect,
// unless the guest wrote again in the meantime (that newer turn gets its own answer).
const PENDING_FILE = path.join(DIR, 'pending-replies.json');
const pendingReplies = new Map(Object.entries(readJson(PENDING_FILE, {})));
function savePendingReplies() { writeJsonAtomic(PENDING_FILE, Object.fromEntries(pendingReplies)); }
async function deliverPendingReplies(sock) {
  for (const [key, p] of [...pendingReplies]) {
    if (!p || Date.now() - p.at > 12 * 60 * 60 * 1000) { pendingReplies.delete(key); continue; }
    if (bursts.has(key)) { pendingReplies.delete(key); continue; }
    if (isChatPaused({ remoteJid: p.jid, remoteJidAlt: '', senderKey: key, phone: sessions[key]?.phone || '' })) {
      log(`[takeover] skipping auto-reply for ${key || p.jid} (human takeover active)`);
      continue;
    }
    try {
      await sleep(1500);
      await sendBotMessage(sock, p.jid, { text: p.reply, linkPreview: null });
      const session = (sessions[key] ||= { phone: key, jid: p.jid, name: '', history: [], locale: 'es' });
      pushHistory(session, 'assistant', p.reply);
      saveSessions();
      if (Array.isArray(p.images) && p.images.length) await sendPropertyPhotos(sock, p.jid, p.images, key);
      pendingReplies.delete(key);
      log(`PENDING REPLY SENT to ${key} via ${p.via || '?'}: in="${String(p.text || '').slice(0, 80).replace(/\n/g, ' | ')}" out="${p.reply.slice(0, 100)}"`);
    } catch (err) {
      log(`pending reply to ${key} still failing: ${err?.message || err}`);
      break;
    }
  }
  savePendingReplies();
}

async function onMessage(sock, msg, source = 'notify') {
  const jid = msg.key?.remoteJid || '';
  const skip = (reason) => { if (source === 'append') log(`append message from ${jid || 'unknown'} skipped: ${reason}`); };
  if (!msg.message) {
    skip(`no decrypted content (stub ${msg.messageStubType ?? 'none'})`);
    return;
  }
  if (isIgnoredJid(jid) || !isDirectJid(jid)) { skip('not a direct chat'); return; }
  const ownLid = sock.user?.lid ? sock.user.lid.split(':')[0] + '@lid' : '';
  const isSelfChat = jid === `${PHONE}@s.whatsapp.net` || (ownLid && jid === ownLid);
  let selfTestOverride = null;
  if (msg.key?.fromMe) {
    if (!isSelfChat) { handleOwnerFromMe(msg, source); return; }
    const rawContent = normalizeMessageContent(msg.message);
    const rawText = extractText(rawContent);
    if (!/^!test\s+/i.test(rawText)) { skip('fromMe self chat without !test'); return; }
    selfTestOverride = rawText.replace(/^!test\s+/i, '').trim();
    if (!selfTestOverride) return;
  }
  const id = msg.key.id;
  if (!id || processed.has(id)) { skip(!id ? 'no message id' : 'already processed'); return; }
  rememberProcessed(id);

  const content = normalizeMessageContent(msg.message);
  if (!content || content.protocolMessage || content.reactionMessage || content.senderKeyDistributionMessage) {
    skip(`non-conversation content (${content ? Object.keys(content).join(',') : 'empty'})`);
    return;
  }

  const phone = senderPhone(msg);
  const senderKey = phone || jid;
  const session = (sessions[senderKey] ||= { phone: phone || null, jid, name: msg.pushName || '', history: [], locale: 'es' });
  if (msg.pushName) session.name = msg.pushName;
  if (phone) session.phone = phone;
  if (isChatPaused({ remoteJid: jid, remoteJidAlt: msg.key?.remoteJidAlt || '', senderKey, phone })) {
    log(`[takeover] skipping auto-reply for ${senderKey || jid} (human takeover active)`);
    return;
  }

  let text = selfTestOverride !== null ? selfTestOverride : extractText(content);
  const isVoice = Boolean(content.audioMessage);
  const isOtherMedia = !text && !isVoice && Boolean(content.imageMessage || content.videoMessage || content.documentMessage || content.stickerMessage || content.locationMessage || content.contactMessage);
  if (!text && !isVoice && !isOtherMedia) {
    skip(`no text (${Object.keys(content).join(',')})`);
    log('ignoring non-text message from', senderKey, 'keys:', Object.keys(content).join(','));
    return;
  }

  let transcriptFailed = false;
  if (isVoice) {
    try {
      const t = await handleVoiceNote(sock, msg);
      if (t?.text) {
        text = t.text;
        log(`voice note from ${senderKey} transcribed (${t.language || '?'}): ${text.slice(0, 120)}`);
      } else {
        transcriptFailed = true;
        log(`voice note from ${senderKey} not transcribed: ${t?.error || 'empty transcript'}`);
      }
    } catch (err) {
      transcriptFailed = true;
      log(`voice note download/transcription failed for ${senderKey}:`, err?.message || err);
    }
  }
  if (source === 'append') log(`append message from ${senderKey} accepted: "${String(text).slice(0, 80)}"`);
  if (pendingReplies.has(senderKey)) { pendingReplies.delete(senderKey); savePendingReplies(); }
  cancelFollowUpOnGuestMessage(senderKey);
  noteTrustAlert(senderKey, session, text);
  bufferBurst({ sock, jid, remoteJidAlt: msg.key?.remoteJidAlt || '', id, senderKey, session, text, isVoice, isOtherMedia, transcriptFailed });
}

// ---------- connection ----------
let pairingRequested = false;
let pairingTimer = null;
let reconnectAttempts = 0;
let stopped = false;
let currentSock = null;

// Reconnect reliability: never let a hung version fetch or a stuck socket
// leave the bridge offline. Last known good WhatsApp Web version used by this bridge.
let cachedBaileysVersion = [2, 3000, 1060740457];
const VERSION_FETCH_TIMEOUT_MS = 5000;
const CONNECT_WATCHDOG_MS = 25000;
let startSeq = 0;
let reconnectTimer = null;
let watchdogTimer = null;
let awaitingOpenSince = 0;
let linkOpen = false;
let sessionRegistered = true;

function withTimeout(promise, ms, label) {
  let timer;
  const timeout = new Promise((_, reject) => {
    timer = setTimeout(() => reject(new Error(`${label} timed out after ${ms}ms`)), ms);
  });
  return Promise.race([promise, timeout]).finally(() => clearTimeout(timer));
}

async function resolveBaileysVersion() {
  try {
    const result = await withTimeout(fetchLatestBaileysVersion(), VERSION_FETCH_TIMEOUT_MS, 'fetchLatestBaileysVersion');
    const version = result?.version;
    if (result?.isLatest && Array.isArray(version) && version.length === 3 && version.every((n) => Number.isFinite(Number(n)))) {
      cachedBaileysVersion = version.map(Number);
      return cachedBaileysVersion;
    }
    log('fetchLatestBaileysVersion did not return a latest version, using cached', cachedBaileysVersion.join('.'));
    return cachedBaileysVersion;
  } catch (err) {
    log('fetchLatestBaileysVersion failed or timed out, using cached version', cachedBaileysVersion.join('.'), err?.message || err);
    return cachedBaileysVersion;
  }
}

function clearReconnectTimer() {
  if (reconnectTimer) {
    clearTimeout(reconnectTimer);
    reconnectTimer = null;
  }
}

function clearWatchdog() {
  if (watchdogTimer) {
    clearTimeout(watchdogTimer);
    watchdogTimer = null;
  }
}

function scheduleStart(delay) {
  if (stopped) return;
  clearReconnectTimer();
  reconnectTimer = setTimeout(() => {
    reconnectTimer = null;
    start().catch((e) => {
      log('restart failed:', e?.message || e);
      scheduleStart(5000);
    });
  }, delay);
}

function armWatchdog() {
  if (watchdogTimer || stopped || linkOpen) return;
  if (!awaitingOpenSince) awaitingOpenSince = Date.now();
  const wait = Math.max(250, CONNECT_WATCHDOG_MS - (Date.now() - awaitingOpenSince));
  watchdogTimer = setTimeout(() => {
    watchdogTimer = null;
    onConnectWatchdog();
  }, wait);
}

function markAwaitingOpen() {
  linkOpen = false;
  if (!awaitingOpenSince) awaitingOpenSince = Date.now();
  armWatchdog();
}

function markOpen() {
  linkOpen = true;
  awaitingOpenSince = 0;
  clearWatchdog();
  clearReconnectTimer();
}

function dropSocket(sock) {
  if (!sock) return;
  try { sock.ev.removeAllListeners('connection.update'); } catch {}
  try { sock.ev.removeAllListeners('creds.update'); } catch {}
  try { sock.ev.removeAllListeners('messages.upsert'); } catch {}
  try { sock.end(undefined); } catch {}
  try { sock.ws?.close(); } catch {}
}

function onConnectWatchdog() {
  if (stopped || linkOpen) return;
  const st = readJson(STATUS_FILE, {}).status;
  if (st === 'logged_out' || st === 'waiting_for_pairing' || !sessionRegistered) {
    awaitingOpenSince = 0;
    return;
  }
  const elapsed = awaitingOpenSince ? Date.now() - awaitingOpenSince : CONNECT_WATCHDOG_MS;
  if (elapsed < CONNECT_WATCHDOG_MS - 50) {
    armWatchdog();
    return;
  }
  if (st !== 'reconnecting' && st !== 'connecting' && st !== 'starting' && st !== 'connected') {
    armWatchdog();
    return;
  }
  log(`watchdog: still not open after ${Math.round(elapsed / 1000)}s (status ${st || 'unknown'}), closing stale socket and retrying`);
  startSeq += 1;
  clearReconnectTimer();
  const stale = currentSock;
  currentSock = null;
  dropSocket(stale);
  awaitingOpenSince = Date.now();
  reconnectAttempts += 1;
  writeStatus({ status: 'reconnecting', pairingCode: null });
  scheduleStart(1000);
  armWatchdog();
}

function formatCode(code) {
  const c = String(code || '').replace(/[^A-Z0-9]/gi, '');
  return c.length === 8 ? `${c.slice(0, 4)}-${c.slice(4)}` : c;
}

async function start() {
  const mySeq = ++startSeq;
  markAwaitingOpen();
  if (remoteStateRestoreDone) resetOwnPhoneSessionOnce();
  const { state, saveCreds } = await useMultiFileAuthState(AUTH_DIR);
  if (mySeq !== startSeq || stopped) return;
  sessionRegistered = Boolean(state.creds.registered);
  const version = await resolveBaileysVersion();
  if (mySeq !== startSeq || stopped) return;
  log('Using WhatsApp Web version', version.join('.'));

  if (currentSock) {
    const prev = currentSock;
    currentSock = null;
    dropSocket(prev);
  }

  const sock = makeWASocket({
    ...(version ? { version } : {}),
    auth: state,
    browser: Browsers.ubuntu('Chrome'),
    logger,
    markOnlineOnConnect: false,
    syncFullHistory: false,
  });
  if (mySeq !== startSeq || stopped) {
    dropSocket(sock);
    return;
  }
  currentSock = sock;
  sock.ev.on('creds.update', async () => {
    try { await saveCreds(); } catch (err) { log('saveCreds failed:', err?.message || err); }
    scheduleStateSync('creds.update');
  });

  const requestPairing = async (reason) => {
    if (pairingRequested || state.creds.registered || stopped) return;
    pairingRequested = true;
    if (pairingTimer) clearTimeout(pairingTimer);
    try {
      const code = await sock.requestPairingCode(PHONE);
      const pretty = formatCode(code);
      writeStatus({ status: 'waiting_for_pairing', pairingCode: pretty, qrPath: fs.existsSync(QR_FILE) ? QR_FILE : null, phone: '+' + PHONE });
      log(`PAIRING CODE for +${PHONE}: ${pretty}  (requested on ${reason}). On the phone: WhatsApp > Linked devices > Link a device > Link with phone number instead.`);
    } catch (err) {
      pairingRequested = false;
      log('requestPairingCode failed:', err?.message || err);
      pairingTimer = setTimeout(() => requestPairing('retry'), 10000);
    }
  };

  if (!state.creds.registered) {
    writeStatus({ status: 'starting', pairingCode: null, qrPath: null, phone: '+' + PHONE });
    pairingTimer = setTimeout(() => requestPairing('connecting+3s'), 3000);
  }

  sock.ev.on('connection.update', async (update) => {
    if (mySeq !== startSeq) return;
    const { connection, lastDisconnect, qr } = update;
    if (qr) {
      try {
        await QRCode.toFile(QR_FILE, qr, { width: 512, margin: 2 });
        const prev = readJson(STATUS_FILE, {});
        writeStatus({ qrPath: QR_FILE, ...(prev.status === 'connected' ? {} : { status: state.creds.registered ? 'connecting' : 'waiting_for_pairing' }) });
        log('QR code written to', QR_FILE);
      } catch (err) {
        log('QR render failed:', err?.message || err);
      }
      if (!state.creds.registered) requestPairing('qr');
    }
    if (connection === 'open') {
      markOpen();
      connectedSince = new Date().toISOString();
      reconnectAttempts = 0;
      if (pairingTimer) clearTimeout(pairingTimer);
      writeStatus({ status: 'connected', pairingCode: null, me: sock.user || null, phone: '+' + PHONE });
      log(`CONNECTED as ${sock.user?.id || '?'} (${sock.user?.name || ''}). Listening for customer messages.`);
      if (ownPhoneSessionReset) {
        ownPhoneSessionReset = false;
        Promise.resolve()
          .then(() => sock.assertSessions(['48456542461997:0@lid'], true))
          .catch((err) => log('[fix] assertSessions own phone warn:', err?.message || err))
          .finally(() => {
            syncDirty = true;
            syncStateNow('own-phone-session-reset', { force: true }).catch((err) => log('state sync error:', err?.message || err));
          });
      }
      deliverPendingReplies(sock).catch((err) => log('pending reply delivery error:', err?.message || err));
      const selfTestFile = path.join(DIR, 'send-self-test.txt');
      if (fs.existsSync(selfTestFile)) {
        try {
          const testPrompt = fs.readFileSync(selfTestFile, 'utf8').trim();
          fs.unlinkSync(selfTestFile);
          if (testPrompt) {
            const testSession = { phone: '56900000099', jid: `${PHONE}@s.whatsapp.net`, name: 'Test', history: [], locale: 'es' };
            const out = await getConciergeReply({ phone: '56900000099', text: testPrompt, id: `selftest-${Date.now()}`, session: testSession });
            const msgText = `[Prueba en vivo SummerChile.cl]\nPregunta: "${testPrompt}"\n\n${out.reply}`;
            await sendBotMessage(sock, `${PHONE}@s.whatsapp.net`, { text: msgText });
            log(`SELF-TEST SENT to +${PHONE} via ${out.via}: ${out.reply.slice(0, 140)}`);
          }
        } catch (err) {
          log('SELF-TEST FAILED:', err?.message || err);
        }
      }
    }
    if (connection === 'close') {
      const code = lastDisconnect?.error?.output?.statusCode ?? lastDisconnect?.error?.statusCode;
      connectedSince = null;
      log(`connection closed (code ${code ?? 'unknown'}): ${lastDisconnect?.error?.message || ''}`);
      if (pairingTimer) clearTimeout(pairingTimer);
      pairingRequested = false;
      if (code === DisconnectReason.loggedOut) {
        stopped = true;
        linkOpen = false;
        awaitingOpenSince = 0;
        clearWatchdog();
        clearReconnectTimer();
        writeStatus({ status: 'logged_out', pairingCode: null });
        log('Logged out (401). Not reconnecting. Delete auth_state to pair again.');
        return;
      }
      if (stopped) return;
      reconnectAttempts += 1;
      const delay = code === DisconnectReason.restartRequired ? 1000 : Math.min(30000, 2000 * reconnectAttempts);
      const prev = readJson(STATUS_FILE, {});
      writeStatus({ status: prev.status === 'connected' ? 'reconnecting' : (state.creds.registered ? 'connecting' : 'waiting_for_pairing') });
      log(`reconnecting in ${delay} ms (attempt ${reconnectAttempts})`);
      if (state.creds.registered) markAwaitingOpen();
      scheduleStart(delay);
    }
  });

  sock.ev.on('messages.upsert', async ({ messages, type }) => {
    if (type !== 'notify' && type !== 'append') return;
    for (const msg of messages) {
      const jid = msg.key?.remoteJid || '';
      const ownLid = sock.user?.lid ? sock.user.lid.split(':')[0] + '@lid' : '';
      const isSelfChat = jid === `${PHONE}@s.whatsapp.net` || (ownLid && jid === ownLid);
      if (type === 'append') {
        const tsSec = Number(msg.messageTimestamp?.low ?? msg.messageTimestamp ?? 0);
        const ageSec = Date.now() / 1000 - tsSec;
        if (!(tsSec > 0 && ageSec <= 180)) continue;
      }
      // Live owner replies arrive as notify. Append replays recent bot echoes after restart
      // and must not pause those chats for 24h.
      if (type === 'notify' && msg.key?.fromMe && !isSelfChat) {
        handleOwnerFromMe(msg, type);
        continue;
      }
      if (type === 'append') {
        if (msg.key?.fromMe) continue;
        const tsSec = Number(msg.messageTimestamp?.low ?? msg.messageTimestamp ?? 0);
        log(`processing recent append message from ${jid || 'unknown'} (age ${Math.round(Date.now() / 1000 - tsSec)}s)`);
      }
      onMessage(sock, msg, type).catch((err) => log('message handler error:', err?.message || err));
    }
  });
}

process.on('uncaughtException', (err) => log('uncaughtException:', err?.stack || err));
process.on('unhandledRejection', (err) => log('unhandledRejection:', err?.stack || err));
let shuttingDown = false;
async function shutdown(signal) {
  if (shuttingDown) return;
  shuttingDown = true;
  log(signal + ' received, saving state before exit');
  if (syncTimer) { clearTimeout(syncTimer); syncTimer = null; }
  if (outboundSyncTimer) { clearTimeout(outboundSyncTimer); outboundSyncTimer = null; }
  syncDirty = true;
  try {
    await Promise.race([
      syncStateNow(signal, { force: true }),
      new Promise((r) => setTimeout(r, 15000)),
    ]);
  } catch (err) {
    log('final state sync failed:', err?.message || err);
  }
  stopped = true;
  clearWatchdog();
  clearReconnectTimer();
  try { currentSock?.end?.(undefined); } catch {}
  process.exit(0);
}
process.on('SIGTERM', () => { shutdown('SIGTERM'); });
process.on('SIGINT', () => { shutdown('SIGINT'); });

async function boot() {
  startHealthServer();
  await restoreRemoteState();
  remoteStateRestoreDone = true;
  resetOwnPhoneSessionOnce();
  loadPersistedState();
  log(`SummerChile WhatsApp bridge starting (pid ${process.pid}, data dir ${DIR})`);
  start().catch((err) => {
    log('start failed:', err?.stack || err);
    scheduleStart(5000);
  });
}

if (process.argv[1] && path.resolve(process.argv[1]) === path.resolve(new URL(import.meta.url).pathname)) {
  boot().catch((err) => {
    log('boot failed:', err?.stack || err);
    loadPersistedState();
    scheduleStart(5000);
  });
}

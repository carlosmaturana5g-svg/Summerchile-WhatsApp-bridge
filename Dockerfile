FROM node:20-slim

ENV NODE_ENV=production
WORKDIR /app

COPY package.json package-lock.json ./
RUN npm ci --omit=dev && npm cache clean --force

COPY index.mjs ./

ENV PORT=10000
EXPOSE 10000

CMD ["node", "index.mjs"]

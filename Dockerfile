FROM node:22-slim
RUN apt-get update \
 && apt-get install -y --no-install-recommends python3 python3-pip ca-certificates git \
 && pip3 install --no-cache-dir --break-system-packages -U "yt-dlp[default,curl-cffi]" \
 && rm -rf /var/lib/apt/lists/*
WORKDIR /app
COPY package.json package-lock.json ./
RUN npm ci --omit=dev
COPY . .
CMD ["node", "yuki-main.mjs"]

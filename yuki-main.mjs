import makeWASocket, {
  DisconnectReason,
  downloadMediaMessage,
  generateWAMessageFromContent,
  getAggregateVotesInPollMessage,
  prepareWAMessageMedia,
  proto,
  useMultiFileAuthState
} from '@whiskeysockets/baileys'
import qrcode from 'qrcode-terminal'
import pino from 'pino'
import { Sticker, StickerTypes } from 'wa-sticker-formatter'
import ffmpegPath from 'ffmpeg-static'
import { scrape } from 'pinterest-scraper/index.mjs'
import { spawn } from 'node:child_process'
import { mkdir, mkdtemp, readdir, readFile, rm, stat, writeFile } from 'node:fs/promises'
import os from 'node:os'
import path from 'node:path'

const BOT_NAME = 'Yuki'
const HELP_LINK_URL = 'https://kittyco.online/'
const logger = pino({ level: 'silent' })
const handled = new Set()
const previousMessageIndex = new Map()
const reactionStickerCache = new Map()
const helpImageBufferCache = new Map()
let pinterestHelpSources = { at: 0, items: [] }
let pinterestHelpRefresh = null
const helpImageLoadPromises = new Map()
const reservedHelpImageIds = new Set()
let recentHelpImageIds = []

// ---- settings ----------------------------------------------------------------
const AUTO_LINK_MENU_IN_PRIVATE = true
const AUTO_LINK_MENU_IN_GROUPS = false
// Combined "sound sticker" (sticker + audio in one message) is unreliable in groups.
// false = in groups send the animated sticker and the audio as two normal messages.
const COMBINED_SOUND_STICKER_IN_GROUPS = true
const MAX_AUDIO_MINUTES = 20
const MAX_AUDIO_MB = 40
const MAX_PARALLEL_JOBS = Math.max(2, Number(process.env.YUKI_PARALLEL_JOBS) || 4) // heavy jobs running at once
const MAX_QUEUED_JOBS = 14 // more than this waiting = "busy, try again"
const MAX_JOBS_PER_USER = 2 // one person cannot hog the bot
const PINTEREST_VIDEO_COUNT = 3 // -p video sends this many (a few quick ones beat eight slow ones)
const STICKER_REACTION_MODE = process.env.YUKI_STICKER_REACTION_MODE || 'reaction' // 'reaction' or 'reply'
const PENDING_TTL_MS = 120_000
const OLD_MESSAGE_SECONDS = 90
const HELP_IMAGES_BASE64 = []
const HELP_IMAGE_DIR = process.env.YUKI_HELP_IMAGES_DIR || './help_images'
// Optional: YUKI_OWNERS=94771234567,9477... (always treated as admin in bot commands)
const OWNER_NUMBERS = ['94763525276', ...(process.env.YUKI_OWNERS || '').split(',').map(n => n.replace(/\D/g, '')).filter(Boolean)]
const SETTINGS_FILE = './yuki_settings.json'
// Sticker reactions: put .webp stickers in ./reaction_stickers/ok and ./reaction_stickers/fail
// (or save them from chat: reply to a sticker with -addreact ok / -addreact fail).
// Plain emoji reactions (⏳ ✅ ❌ ❓) on commands are off. Only stickers saved with -addreact are used as reactions.
const EMOJI_REACTIONS = false
const STICKER_REACTIONS = true
const REACTION_DIR = './reaction_stickers'

// Auto status: Yuki views every contact status and reacts with a different emoji each time.
// The owner can switch them live: -autostatus view on/off  and  -autostatus react on/off
const STATUS_REACT_EMOJIS = ['❤️', '🔥', '😍', '😂', '👍', '😮', '🥰', '💯', '✨', '🙌', '😎', '🤩', '💙', '👏', '🎉', '😭']
const STATUS_REACT_MAX_AGE_S = 600 // do not react to statuses older than this (e.g. replayed after a reconnect)

// ---- protobuf patch (sound stickers) -----------------------------------------
function readVarint(buffer, position) {
  let value = 0
  let shift = 0
  for (;;) {
    if (position >= buffer.length) throw new RangeError('Truncated protobuf varint')
    const byte = buffer[position++]
    value += (byte & 0x7f) * 2 ** shift
    if (byte < 0x80) return [value, position]
    shift += 7
    if (shift > 63) throw new RangeError('Invalid protobuf varint')
  }
}

function findLengthField(buffer, start, end, wantedField) {
  let found
  let position = start
  while (position < end) {
    const [tag, afterTag] = readVarint(buffer, position)
    position = afterTag
    const wire = tag % 8
    if (wire === 0) position = readVarint(buffer, position)[1]
    else if (wire === 1) position += 8
    else if (wire === 5) position += 4
    else if (wire === 2) {
      const [length, afterLength] = readVarint(buffer, position)
      position = afterLength + length
      if (Math.floor(tag / 8) === wantedField) found = buffer.subarray(afterLength, position)
    } else return undefined
  }
  return position === end ? found : undefined
}

function addProtoMessageField(outer, fieldName, fieldNumber, inner) {
  if (!outer || !inner || fieldName in outer.prototype) return
  Object.defineProperty(outer.prototype, fieldName, { value: null, writable: true, configurable: true })
  const { encode, decode, fromObject, toObject } = outer
  const tag = fieldNumber * 8 + 2
  outer.encode = function (message, writer) {
    const output = encode.call(this, message, writer)
    const value = message?.[fieldName]
    if (value != null) inner.encode(value, output.uint32(tag).fork()).ldelim()
    return output
  }
  outer.decode = function (reader, length, endGroup) {
    const isBytes = reader instanceof Uint8Array
    const buffer = isBytes ? reader : reader.buf
    const start = isBytes ? 0 : reader.pos
    const end = length === undefined ? (isBytes ? reader.length : reader.len) : start + length
    const message = decode.call(this, reader, length, endGroup)
    if (endGroup === undefined) {
      const value = findLengthField(buffer, start, end, fieldNumber)
      if (value) message[fieldName] = inner.decode(value)
    }
    return message
  }
  outer.fromObject = function (object) {
    const message = fromObject.call(this, object)
    const value = object?.[fieldName]
    if (message !== object && value != null) message[fieldName] = inner.fromObject(value)
    return message
  }
  outer.toObject = function (message, options) {
    const object = toObject.call(this, message, options)
    const value = message?.[fieldName]
    if (value != null) object[fieldName] = inner.toObject(value, options)
    return object
  }
}

// Sound stickers also carry StickerMessage field 24 = 0 (varint). Baileys does not know it.
function addProtoVarintField(outer, fieldName, fieldNumber) {
  if (!outer || fieldName in outer.prototype) return
  Object.defineProperty(outer.prototype, fieldName, { value: null, writable: true, configurable: true })
  const encode = outer.encode
  outer.encode = function (message, writer) {
    const output = encode.call(this, message, writer)
    const value = message?.[fieldName]
    if (value != null) output.uint32(fieldNumber * 8).uint32(value)
    return output
  }
}

function patchSoundStickerProto(baileysProto) {
  const message = baileysProto?.Message
  if (!message?.StickerMessage || !message?.AudioMessage || !message?.FutureProofMessage) {
    throw new Error('Baileys protobuf is incompatible with sound stickers. Update @whiskeysockets/baileys.')
  }
  addProtoVarintField(message.StickerMessage, 'soundFlag24', 24)
  addProtoMessageField(message.StickerMessage, 'audioMessage', 26, message.AudioMessage)
  addProtoMessageField(message, 'audioStickerMessage', 134, message.FutureProofMessage)
}
patchSoundStickerProto(proto)

// Sticker reactions are a sticker message linked to the reacted message (association type 11).
const STICKER_REACTION_SUPPORTED = Boolean(proto.MessageContextInfo && 'messageAssociation' in proto.MessageContextInfo.prototype)
if (!STICKER_REACTION_SUPPORTED) console.warn('This Baileys version has no messageAssociation field, so sticker reactions are off (emoji reactions still work).')

// ---- persistent group settings -----------------------------------------------
let settings = { groups: {}, helpImageHistory: [] }
let saveTimer

async function loadSettings() {
  try {
    settings = JSON.parse(await readFile(SETTINGS_FILE, 'utf8'))
    settings.groups ??= {}
    settings.helpImageHistory = Array.isArray(settings.helpImageHistory) ? settings.helpImageHistory.slice(-50) : []
    recentHelpImageIds = [...settings.helpImageHistory]
    // One-time reset: older versions had cards ON by default, which hid replies from other people.
    if (!settings.cardsResetV2) {
      settings.cards = false
      settings.cardsResetV2 = true
      saveSettings()
    }
  } catch {
    settings = { groups: {}, helpImageHistory: [], cards: false, cardsResetV2: true }
    recentHelpImageIds = []
  }
}

function saveSettings() {
  clearTimeout(saveTimer)
  saveTimer = setTimeout(() => {
    writeFile(SETTINGS_FILE, JSON.stringify(settings, null, 2)).catch(error => console.warn('Could not save settings:', error.message))
  }, 300)
}

// ---- .offline / .online (owner only) -----------------------------------------
// Offline mode keeps Yuki's presence 'unavailable' and stops "typing…". WhatsApp presence expires, so it is re-sent.
// Caveat: this cannot hide the blue read tick when the owner opens the real WhatsApp app on their phone.
// That is controlled on the phone (Settings → Privacy → Read receipts), not by this code.
let offlineTimer = null

function stopOfflineTimer() {
  clearInterval(offlineTimer)
  offlineTimer = null
}

function startOfflineTimer(sock) {
  stopOfflineTimer()
  const send = () => sock.sendPresenceUpdate('unavailable').catch(error => console.warn('Offline presence failed:', error.message))
  void send()
  offlineTimer = setInterval(send, 25_000)
}

async function handleOfflineToggle(sock, jid, message, name) {
  if (!isOwner(message, jid)) return // silent for everyone else
  settings.offline = name === 'offline'
  saveSettings()
  if (settings.offline) startOfflineTimer(sock)
  else stopOfflineTimer()
  const text = settings.offline ? 'Offline mode is *on*. Yuki stays offline and never shows typing.' : 'Offline mode is *off*.'
  await sock.sendMessage(jid, { text }, { quoted: message })
}

function markHelpImageUsed(id) {
  recentHelpImageIds = [...recentHelpImageIds.filter(item => item !== id), id].slice(-50)
  settings.helpImageHistory = [...recentHelpImageIds]
  saveSettings()
}

function groupCfg(jid) {
  const cfg = (settings.groups[jid] ??= {})
  cfg.welcome ??= false
  cfg.goodbye ??= false
  cfg.antilink ??= false
  cfg.antispam ??= false
  cfg.maxWarns ??= 3
  cfg.warns ??= {}
  return cfg
}

// ---- sent-message store (lets WhatsApp retry/decrypt group messages) ---------
const sentStore = new Map()
function rememberSent(sent) {
  if (!sent?.key?.id || !sent.message) return
  sentStore.set(sent.key.id, sent.message)
  while (sentStore.size > 300) sentStore.delete(sentStore.keys().next().value)
}

// ---- message helpers ---------------------------------------------------------
function unwrap(message) {
  let node = message
  for (let i = 0; i < 8 && node; i++) {
    if (node.ephemeralMessage?.message) node = node.ephemeralMessage.message
    else if (node.viewOnceMessage?.message) node = node.viewOnceMessage.message
    else if (node.viewOnceMessageV2?.message) node = node.viewOnceMessageV2.message
    else if (node.viewOnceMessageV2Extension?.message) node = node.viewOnceMessageV2Extension.message
    else if (node.documentWithCaptionMessage?.message) node = node.documentWithCaptionMessage.message
    else if (node.editedMessage?.message) node = node.editedMessage.message
    else break
  }
  return node ?? {}
}

function textOf(message) {
  const node = unwrap(message?.message ?? message)
  return node.conversation
    ?? node.extendedTextMessage?.text
    ?? node.imageMessage?.caption
    ?? node.videoMessage?.caption
    ?? node.documentMessage?.caption
    ?? ''
}

function contextOf(message) {
  const node = unwrap(message)
  return node.extendedTextMessage?.contextInfo
    ?? node.imageMessage?.contextInfo
    ?? node.videoMessage?.contextInfo
    ?? node.documentMessage?.contextInfo
    ?? node.stickerMessage?.contextInfo
    ?? null
}

function parseCommand(text) {
  const match = text.trim().match(/^([.!-])([a-z0-9][a-z0-9_-]*)(?:\s+([\s\S]*))?$/i)
  return match ? { name: match[2].toLowerCase(), args: (match[3] ?? '').trim() } : null
}

function messageScope(message, jid) {
  const sender = message.key?.participant ?? (message.key?.fromMe ? 'linked-account' : jid)
  return `${jid}|${sender}`
}

function timestampSeconds(message) {
  const raw = message?.messageTimestamp
  if (raw == null) return 0
  if (typeof raw === 'object') return typeof raw.toNumber === 'function' ? raw.toNumber() : Number(raw.low ?? 0)
  return Number(raw)
}

const isGroup = jid => jid.endsWith('@g.us')

function mediaKind(node) {
  if (node.imageMessage) return 'image'
  if (node.videoMessage) return 'video'
  const mime = node.documentMessage?.mimetype ?? ''
  if (mime.startsWith('image/')) return 'image'
  if (mime.startsWith('video/')) return 'video'
  return null
}

// WhatsApp often strips the download link from a quoted (replied-to) media message, which gives
// "No valid media URL or directPath present in message". So Yuki keeps the full original media
// messages it has seen and uses those when someone replies to them.
const incomingStore = new Map()
function rememberIncoming(message) {
  const id = message?.key?.id
  if (!id || !message.message) return
  const node = unwrap(message.message)
  if (!(node.imageMessage || node.videoMessage || node.audioMessage || node.documentMessage || node.stickerMessage)) return
  incomingStore.set(id, message)
  while (incomingStore.size > 400) incomingStore.delete(incomingStore.keys().next().value)
}

function quotedSource(jid, context) {
  const cached = incomingStore.get(context.stanzaId)
  if (cached) return cached
  return {
    key: { remoteJid: jid, id: context.stanzaId, participant: context.participant, fromMe: false },
    message: context.quotedMessage
  }
}

const OLD_MEDIA_RE = /No valid media URL|directPath/i

function findMedia(message, jid) {
  const own = unwrap(message.message)
  const ownKind = mediaKind(own)
  if (ownKind) return { kind: ownKind, source: message }
  const context = contextOf(message.message)
  if (context?.quotedMessage) {
    const quotedKind = mediaKind(unwrap(context.quotedMessage))
    if (quotedKind) {
      return { kind: quotedKind, source: quotedSource(jid, context) }
    }
  }
  return null
}

async function react(sock, message, emoji) {
  try {
    if (!EMOJI_REACTIONS || !message?.key) return
    await sock.sendMessage(message.key.remoteJid, { react: { text: emoji, key: message.key } })
  } catch (error) {
    console.warn('Reaction failed:', error.message)
  }
}

// ---- link helpers ------------------------------------------------------------
const SOCIAL_HOSTS = ['fb.com', 'fb.me', 'threads.net', 'vimeo.com', 'dailymotion.com', 'twitch.tv', 'snapchat.com', 'tumblr.com', 'bilibili.com', 'streamable.com', 'likee.video', 'tiktok.com', 'instagram.com', 'instagr.am', 'l.instagram.com', 'youtube.com', 'youtu.be', 'twitter.com', 'x.com', 'facebook.com', 'fb.watch', 'reddit.com', 'pinterest.com', 'pin.it', 'vm.tiktok.com']
const DIRECT_IMAGE_RE = /\.(jpe?g|png|webp|bmp)(\?|#|$)/i

function extractUrls(text) {
  return (String(text ?? '').match(/https?:\/\/[^\s<>"']+/gi) ?? []).map(url => url.replace(/[),.!?]+$/, ''))
}

function isSocialUrl(raw) {
  try {
    const host = new URL(raw).hostname.toLowerCase().replace(/^www\./, '')
    return SOCIAL_HOSTS.some(domain => host === domain || host.endsWith(`.${domain}`))
  } catch {
    return false
  }
}

function findSocialVideoUrl(text) {
  return extractUrls(text).find(isSocialUrl) ?? null
}

// link from the command args, the message itself, or the message it replies to
function resolveLink(message, args) {
  const quoted = contextOf(message.message)?.quotedMessage
  const candidates = [args, textOf(message), quoted ? textOf(quoted) : '']
  for (const text of candidates) {
    const urls = extractUrls(text)
    if (urls.length) return urls[0]
  }
  return null
}

function parseStart(args) {
  const match = String(args ?? '').replace(/https?:\/\/\S+/gi, '').trim().match(/^(\d+(?:\.\d+)?)/)
  return match ? Math.min(Number(match[1]), 600) : null
}

// ---- pending conversation flows (-s then link, then start second) ------------
const pendingFlows = new Map()

function getPending(scope) {
  const pending = pendingFlows.get(scope)
  if (pending && Date.now() - pending.createdAt > PENDING_TTL_MS) {
    pendingFlows.delete(scope)
    return null
  }
  return pending ?? null
}

function setPending(scope, data) {
  pendingFlows.set(scope, { ...data, createdAt: Date.now() })
}

// ---- process helpers ---------------------------------------------------------
// Sinhala/Tamil song titles crash Python's console output on Windows unless it is forced to UTF-8.
const UTF8_ENV = { ...process.env, PYTHONIOENCODING: 'utf-8', PYTHONUTF8: '1' }
// Heavy work (downloads, ffmpeg) runs through this queue. A finished job hands its slot straight to the next
// waiting job, so the limit is never exceeded. If too many people are already waiting, new requests get
// a "busy" answer instead of piling up and making everybody slower.
let activeJobs = 0
const jobWaiters = []
async function limited(task) {
  if (activeJobs >= MAX_PARALLEL_JOBS) {
    if (jobWaiters.length >= MAX_QUEUED_JOBS) {
      const error = new Error('Yuki is busy right now')
      error.code = 'BUSY'
      throw error
    }
    await new Promise(resolve => jobWaiters.push(resolve)) // the slot is handed over by the job that finished
  } else {
    activeJobs++
  }
  try { return await task() }
  finally {
    const next = jobWaiters.shift()
    if (next) next() // keep the slot, give it to the next job
    else activeJobs--
  }
}

// ffmpeg starts threads for every CPU of the host machine, not of this small container, and a single video
// conversion then needs more than 1 GB of memory and gets killed. Cap the threads for both reading and encoding.
function capThreads(args) {
  if (!args.includes('libx264')) return args
  const capped = args.flatMap(arg => arg === '-i' ? ['-threads', '2', '-i'] : [arg])
  capped.splice(-1, 0, '-threads', '2') // the output file is the last argument
  return capped
}

function run(executable, args, { timeoutMs = 120_000, okCodes = [0] } = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(executable, capThreads(args), { stdio: ['ignore', 'ignore', 'pipe'], windowsHide: true, env: UTF8_ENV })
    let stderr = ''
    child.stderr.on('data', chunk => {
      stderr += chunk.toString()
      if (stderr.length > 4000) stderr = stderr.slice(-4000)
    })
    const timer = setTimeout(() => child.kill('SIGKILL'), timeoutMs)
    child.on('error', error => {
      clearTimeout(timer)
      reject(error)
    })
    child.on('close', code => {
      clearTimeout(timer)
      if (okCodes.includes(code)) resolve()
      else reject(new Error(stderr.trim() || `${executable} exited with code ${code}`))
    })
  })
}

const BOT_CHECK_RE = /confirm you.{1,3}re not a bot/i

async function runYtDlp(args, options = {}) {
  const candidates = [
    ['yt-dlp', []],
    ['py', ['-m', 'yt_dlp']],
    ['python', ['-m', 'yt_dlp']],
    ['python3', ['-m', 'yt_dlp']]
  ]
  const extra = await getYtDlpExtraArgs()
  for (const [exe, prefix] of candidates) {
    try {
      await run(exe, [...prefix, ...extra, ...args], options)
      return
    } catch (error) {
      if (error.code === 'ENOENT') continue
      // YouTube often asks servers to "confirm you're not a bot". The embedded player usually still works.
      if (BOT_CHECK_RE.test(error.message) && !args.includes('--extractor-args')) {
        try {
          await run(exe, [...prefix, ...extra, '--extractor-args', 'youtube:player_client=web_embedded', ...args], options)
          return
        } catch (retryError) { console.warn('Embedded player retry failed:', retryError.message.slice(0, 140)) }
      }
      throw new Error(`yt-dlp failed: ${error.message}`)
    }
  }
  throw new Error('yt-dlp was not found. Install it with: python -m pip install -U yt-dlp')
}

async function downloadBuffer(url, maxBytes = 15 * 1024 * 1024) {
  const response = await fetch(url, {
    signal: AbortSignal.timeout(20_000),
    headers: { 'user-agent': 'Mozilla/5.0 (compatible; YukiStickerBot/2.0)' }
  })
  if (!response.ok) throw new Error(`Image download returned HTTP ${response.status}`)
  if (!(response.headers.get('content-type') ?? '').startsWith('image/')) throw new Error('That link was not an image.')
  if (Number(response.headers.get('content-length') ?? 0) > maxBytes) throw new Error('Image is too large.')
  const chunks = []
  let size = 0
  for await (const chunk of response.body) {
    size += chunk.length
    if (size > maxBytes) throw new Error('Image is too large.')
    chunks.push(chunk)
  }
  return Buffer.concat(chunks)
}

async function downloadPageImage(pageUrl) {
  let lastError = new Error('No picture found on that page.')
  // The link-preview bot user agent makes Facebook / Instagram / Threads show their public preview picture.
  for (const ua of [FB_CRAWLER_UA, 'Mozilla/5.0 (compatible; YukiStickerBot/2.0)', SOCIAL_UA]) {
    try {
      const response = await fetch(pageUrl, { redirect: 'follow', signal: AbortSignal.timeout(15_000), headers: { 'user-agent': ua, 'accept-language': 'en-US,en;q=0.9' } })
      if (!response.ok) throw new Error(`Page returned HTTP ${response.status}`)
      const html = (await response.text()).slice(0, 600_000)
      const match = html.match(/<meta[^>]+property=["']og:image(?::secure_url)?["'][^>]+content=["']([^"']+)["']/i)
        ?? html.match(/<meta[^>]+content=["']([^"']+)["'][^>]+property=["']og:image(?::secure_url)?["']/i)
        ?? html.match(/<meta[^>]+name=["']twitter:image["'][^>]+content=["']([^"']+)["']/i)
      if (!match) throw new Error('No picture found on that page.')
      return await downloadBuffer(unescapeJsonUrl(match[1]))
    } catch (error) { lastError = error }
  }
  throw lastError
}

// ---- stickers ----------------------------------------------------------------
async function makeStaticSticker(buffer) {
  if (!buffer?.length || buffer.length > 15 * 1024 * 1024) throw new Error('Image is empty or larger than 15 MB.')
  return new Sticker(buffer, {
    pack: 'YUKI', author: 'YUKI', type: StickerTypes.DEFAULT,
    quality: 82, maxSize: 100 * 1024
  }).toBuffer()
}

// ---- social links: resolve share links and read the video straight from the page when yt-dlp cannot ----
const SOCIAL_UA = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0 Safari/537.36'
const FB_CRAWLER_UA = 'facebookexternalhit/1.1 (+http://www.facebook.com/externalhit_uatext.php)'

// facebook.com/share/..., fb.watch, pin.it etc. are short redirect links: follow them to the real post address.
async function resolveSocialUrl(raw) {
  try {
    const host = new URL(raw).hostname.toLowerCase().replace(/^www\./, '')
    const short = host === 'fb.watch' || host === 'pin.it' || host === 'l.instagram.com' || host === 'instagr.am'
      || (/(^|\.)facebook\.com$|^fb\.com$/.test(host) && /\/share\//.test(raw))
    if (!short) return raw
    const response = await fetch(raw, { redirect: 'follow', signal: AbortSignal.timeout(12_000), headers: { 'user-agent': SOCIAL_UA } })
    const final = response.url || raw
    // a login wall redirect is useless; keep the original link then
    return /\/login|checkpoint/i.test(final) ? raw : final
  } catch { return raw }
}

function facebookVariants(raw) {
  try {
    const url = new URL(raw)
    if (!/(^|\.)facebook\.com$/i.test(url.hostname) && url.hostname !== 'fb.watch') return []
    const out = []
    const id = url.searchParams.get('v') || url.pathname.match(/\/(?:reel|videos?)\/(\d{6,})/)?.[1]
    if (id) out.push(`https://www.facebook.com/watch/?v=${id}`, `https://m.facebook.com/watch/?v=${id}`, `https://www.facebook.com/reel/${id}`)
    const mobile = new URL(raw); mobile.hostname = 'm.facebook.com'
    out.push(mobile.href)
    return [...new Set(out)].filter(item => item !== raw)
  } catch { return [] }
}

function unescapeJsonUrl(value) {
  return String(value).replace(/\\\//g, '/').replace(/\\u0025/gi, '%').replace(/\\u0026/gi, '&').replace(/\\u003d/gi, '=').replace(/\\u002f/gi, '/').replace(/&amp;/g, '&').trim()
}

// Reads the page like a link-preview bot does and returns a direct video file address (public posts only).
async function scrapeVideoUrl(pageUrl) {
  for (const ua of [FB_CRAWLER_UA, SOCIAL_UA]) {
    try {
      const response = await fetch(pageUrl, { redirect: 'follow', signal: AbortSignal.timeout(15_000), headers: { 'user-agent': ua, 'accept-language': 'en-US,en;q=0.9' } })
      if (!response.ok) continue
      const html = (await response.text()).slice(0, 2_000_000)
      const patterns = [
        /<meta[^>]+property=["']og:video(?::secure_url|:url)?["'][^>]+content=["']([^"']+)["']/i,
        /<meta[^>]+content=["']([^"']+)["'][^>]+property=["']og:video(?::secure_url|:url)?["']/i,
        /"browser_native_hd_url":"([^"]+)"/, /"playable_url_quality_hd":"([^"]+)"/, /"browser_native_sd_url":"([^"]+)"/, /"playable_url":"([^"]+)"/,
        /"hd_src(?:_no_ratelimit)?":"([^"]+)"/, /"sd_src(?:_no_ratelimit)?":"([^"]+)"/, /"video_url":"([^"]+)"/, /"contentUrl":"([^"]+)"/
      ]
      for (const pattern of patterns) {
        const found = html.match(pattern)?.[1]
        if (!found) continue
        const url = unescapeJsonUrl(found)
        if (/^https?:\/\//i.test(url) && !/\.(?:jpe?g|png|webp)(\?|$)/i.test(url)) return url
      }
    } catch { /* try the next user agent */ }
  }
  return null
}

async function downloadFileTo(url, file, maxBytes = 60 * 1024 * 1024) {
  const response = await fetch(url, { signal: AbortSignal.timeout(60_000), headers: { 'user-agent': SOCIAL_UA, referer: 'https://www.facebook.com/' } })
  if (!response.ok) throw new Error(`Video download returned HTTP ${response.status}`)
  const chunks = []
  let size = 0
  for await (const chunk of response.body) {
    size += chunk.length
    if (size > maxBytes) throw new Error('Video is too large.')
    chunks.push(chunk)
  }
  if (!size) throw new Error('The video file was empty.')
  await writeFile(file, Buffer.concat(chunks))
  return file
}

async function downloadSocialVideo(url, folder) {
  const outputTemplate = path.join(folder, 'source.%(ext)s')
  const find = async () => (await readdir(folder)).find(name => /^source\.(mp4|mkv|webm|mov|m4v|gif)$/i.test(name))
  const resolved = await resolveSocialUrl(url)
  const candidates = [...new Set([resolved, url, ...facebookVariants(resolved)])]
  let lastError = null
  // 1) yt-dlp on the link, then on the Facebook variants (share links, reel / watch / mobile addresses)
  for (const candidate of candidates) {
    try {
      await runYtDlp([
        '--no-playlist', '--no-progress', '--max-filesize', '50M',
        '--socket-timeout', '15', '--retries', '2', '--fragment-retries', '2', '--concurrent-fragments', '4',
        '--user-agent', SOCIAL_UA,
        '--ffmpeg-location', ffmpegPath || 'ffmpeg',
        '-f', 'bv*[ext=mp4]+ba[ext=m4a]/b[ext=mp4]/bv*+ba/b',
        '--merge-output-format', 'mp4', '-o', outputTemplate, candidate
      ], { timeoutMs: 150_000 })
      const name = await find()
      if (name) return path.join(folder, name)
      lastError = new Error('The downloader did not produce a video file.')
    } catch (error) {
      lastError = error
      if (/yt-dlp was not found/i.test(error.message)) throw error
      console.warn('yt-dlp failed for', candidate.slice(0, 80), '-', error.message.slice(0, 120))
      for (const name of await readdir(folder)) await rm(path.join(folder, name), { recursive: true, force: true })
    }
  }
  // 2) read the page itself (public posts): og:video / playable_url, like a link-preview bot does
  for (const candidate of candidates) {
    const direct = await scrapeVideoUrl(candidate)
    if (!direct) continue
    try {
      const file = path.join(folder, 'source.mp4')
      await downloadFileTo(direct, file)
      return file
    } catch (error) { console.warn('Direct page video failed:', error.message.slice(0, 120)) }
  }
  throw lastError ?? new Error('The downloader did not produce a video file.')
}

const DIRECT_MEDIA_RE = /\.(mp4|m3u8|webm|mov|m4v)(\?|#|$)/i

// Stickers only need 10 seconds at sticker size, so download just that part at low resolution.
// If the partial download is not possible for a site, fall back to the whole video.
async function downloadStickerSource(url, folder, startSecond = 0) {
  const find = async () => (await readdir(folder)).find(name => /^source\.(mp4|mkv|webm|mov|m4v|gif)$/i.test(name))
  // Fast path: only the needed seconds, for sites that support it (YouTube, TikTok...).
  // Share links (Facebook etc.) are resolved first. Any failure here just moves on to the full download,
  // which has more fallbacks (Facebook variants, reading the page directly).
  if (!/facebook\.com|fb\.watch|fb\.com/i.test(url)) {
    try {
      await runYtDlp([
        '--no-playlist', '--no-progress',
        '--socket-timeout', '15', '--retries', '2', '--fragment-retries', '2', '--concurrent-fragments', '4',
        '--user-agent', SOCIAL_UA,
        '--ffmpeg-location', ffmpegPath || 'ffmpeg',
        '-f', 'bv*[height<=480]+ba/b[height<=480]/bv*+ba/b',
        '--download-sections', `*${startSecond}-${startSecond + 12}`,
        ...(startSecond > 0 ? ['--force-keyframes-at-cuts'] : []), // exact start when the clip does not begin at 0
        '--merge-output-format', 'mp4', '-o', path.join(folder, 'source.%(ext)s'), url
      ], { timeoutMs: 80_000 })
      const name = await find()
      if (name) return { file: path.join(folder, name), start: 0 }
    } catch (error) {
      if (/yt-dlp was not found/i.test(error.message)) throw error
      console.warn('Partial download failed, trying the full download:', error.message.slice(0, 140))
      for (const name of await readdir(folder)) await rm(path.join(folder, name), { recursive: true, force: true })
    }
  }
  return { file: await downloadSocialVideo(url, folder), start: startSecond }
}

async function buildVideoSticker(source, folder, startSecond = 0) {
  const clip = path.join(folder, 'yuki-clip.mp4')
  const remote = /^https?:\/\//i.test(source) // a direct video link: ffmpeg reads only the part it needs
  // fps first = far fewer frames to process; the blurred backdrop is made small and scaled up (cheap).
  // (about 3.5x faster than blurring every full-size frame, same 512x512 / 10 fps result)
  const squareFilter = [
    'fps=10,split[bg][fg]',
    '[bg]scale=128:128:force_original_aspect_ratio=increase,crop=128:128,boxblur=5:1,scale=512:512[blur]',
    '[fg]scale=512:512:force_original_aspect_ratio=decrease[subject]',
    '[blur][subject]overlay=(W-w)/2:(H-h)/2,setsar=1,format=yuv420p[vout]'
  ].join(';')
  await run(ffmpegPath || 'ffmpeg', [
    '-y',
    ...(remote ? ['-user_agent', 'Mozilla/5.0', '-rw_timeout', '15000000'] : []),
    ...(startSecond > 0 ? ['-ss', String(startSecond)] : []), '-i', source,
    '-t', '10', '-filter_complex', squareFilter, '-map', '[vout]', '-map', '0:a:0?',
    '-c:v', 'libx264', '-preset', 'ultrafast', '-tune', 'stillimage', '-crf', '28', '-pix_fmt', 'yuv420p',
    '-c:a', 'aac', '-b:a', '64k', '-movflags', '+faststart', clip
  ], { timeoutMs: 90_000 })

  // The picture (webp) and the sound are independent, so make both at the same time.
  const [formatted, audio] = await Promise.all([
    new Sticker(clip, {
      pack: 'YUKI', author: 'YUKI', type: StickerTypes.DEFAULT,
      fps: 10, maxDuration: 10, width: 512, height: 512, maxSize: 500 * 1024, quality: 65
    }).toMessage(),
    extractStickerAudio(clip, folder)
  ])
  return { ...formatted, audioPath: audio.audioPath, seconds: audio.seconds }
}

// WhatsApp refuses ("Couldn't play sticker sound") single-pass audio, so encode in two passes:
// clip -> stereo Opus 64k -> mono Opus 32k, max 9.9 seconds.
async function extractStickerAudio(clip, folder) {
  const audioPath = path.join(folder, 'yuki-audio.ogg')
  const pass1Path = path.join(folder, 'yuki-audio-pass1.ogg')
  let hasAudio = false
  let seconds = 9
  try {
    await run(ffmpegPath || 'ffmpeg', [
      '-y', '-i', clip, '-t', '9.9', '-vn', '-c:a', 'libopus', '-b:a', '64k', '-ac', '2', pass1Path
    ], { timeoutMs: 60_000 })
    await run(ffmpegPath || 'ffmpeg', [
      '-y', '-i', pass1Path, '-t', '9.9', '-vn', '-c:a', 'libopus', '-b:a', '32k', '-ac', '1', audioPath
    ], { timeoutMs: 60_000 })
    const size = (await stat(audioPath)).size
    hasAudio = size > 2000 && size <= 1_000_000
    if (hasAudio) seconds = await probeSeconds(audioPath)
    else await rm(audioPath, { force: true })
  } catch {
    await rm(audioPath, { force: true })
  } finally {
    await rm(pass1Path, { force: true })
  }
  return { audioPath: hasAudio ? audioPath : null, seconds }
}

async function probeSeconds(file) {
  try {
    await run(ffmpegPath || 'ffmpeg', ['-i', file], { timeoutMs: 15_000 })
  } catch (error) {
    const match = String(error.message).match(/Duration:\s*(\d+):(\d+):(\d+(?:\.\d+)?)/)
    if (match) return Math.max(1, Math.min(10, Math.ceil(Number(match[1]) * 3600 + Number(match[2]) * 60 + Number(match[3]))))
  }
  return 9
}

async function makeVideoSticker(url, startSecond = 0) {
  const folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-video-'))
  try {
    if (DIRECT_MEDIA_RE.test(url)) {
      // direct video file/stream (Pinterest etc.): straight into ffmpeg, no slow yt-dlp start-up
      try {
        return { folder, ...(await buildVideoSticker(url, folder, startSecond)) }
      } catch (error) {
        console.warn('Direct ffmpeg read failed, trying yt-dlp:', error.message.slice(0, 120))
      }
    }
    const { file, start } = await downloadStickerSource(url, folder, startSecond)
    return { folder, ...(await buildVideoSticker(file, folder, start)) }
  } catch (error) {
    await rm(folder, { recursive: true, force: true })
    throw error
  }
}

async function makeVideoStickerFromBuffer(buffer, startSecond = 0) {
  if (!buffer?.length || buffer.length > 30 * 1024 * 1024) throw new Error('Video is empty or larger than 30 MB.')
  const folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-video-'))
  try {
    const source = path.join(folder, 'source.mp4')
    await writeFile(source, buffer)
    return { folder, ...(await buildVideoSticker(source, folder, startSecond)) }
  } catch (error) {
    await rm(folder, { recursive: true, force: true })
    throw error
  }
}

async function sendSoundSticker(sock, jid, sound) {
  if (!sock.user?.id) throw new Error('WhatsApp is not connected yet.')
  const upload = { upload: sock.waUploadToServer }
  // sound.audioMessage = an already-uploaded WhatsApp audio (reused as-is, no download/upload).
  const [audioPart, { stickerMessage }] = await Promise.all([
    sound.audioMessage
      ? { audioMessage: sound.audioMessage }
      : prepareWAMessageMedia({
        audio: sound.audio,
        mimetype: 'audio/ogg; codecs=opus',
        ptt: false,
        seconds: sound.seconds ?? 9
      }, upload),
    prepareWAMessageMedia({
      sticker: sound.sticker,
      isAnimated: true,
      width: sound.width ?? 512,
      height: sound.height ?? 512
    }, upload)
  ])
  const { audioMessage } = audioPart
  const content = {
    audioStickerMessage: {
      message: {
        stickerMessage: {
          ...stickerMessage,
          soundFlag24: 0,
          audioMessage: { ...audioMessage, waveform: sound.waveform ?? audioMessage.waveform }
        }
      }
    }
  }
  const outgoing = generateWAMessageFromContent(jid, content, { userJid: sock.user.id })
  await sock.relayMessage(jid, outgoing.message, { messageId: outgoing.key.id })
}

// Returns true when the sticker had sound.
async function deliverVideoSticker(sock, jid, message, files) {
  if (files.audioPath) {
    const audio = await readFile(files.audioPath)
    const useCombined = !isGroup(jid) || COMBINED_SOUND_STICKER_IN_GROUPS
    if (useCombined) {
      try {
        await sendSoundSticker(sock, jid, { ...files, audio })
        return true
      } catch (error) {
        console.error('Combined sound sticker failed; sending media separately:', error.message)
      }
    }
    await sock.sendMessage(jid, { sticker: files.sticker, isAnimated: files.isAnimated }, { quoted: message })
    await sock.sendMessage(jid, { audio, mimetype: 'audio/ogg; codecs=opus', ptt: false }, { quoted: message })
    return true
  }
  await sock.sendMessage(jid, { sticker: files.sticker, isAnimated: files.isAnimated }, { quoted: message })
  return false
}

function friendlyDownloadError(error, what) {
  const text = String(error?.message ?? '')
  if (/yt-dlp was not found/i.test(text)) return 'Yuki needs yt-dlp installed on the host first: python -m pip install -U yt-dlp'
  if (BOT_CHECK_RE.test(text) || /empty media response|not granting access|login required|rate-limit reached/i.test(text)) return `The site blocked Yuki’s server and wants a login for that ${what}. It may be public; the bot owner needs to add or refresh login cookies.`
  if (/private|login|sign in|age[- ]restrict|confirm your age|cookies|authentication/i.test(text)) return `That ${what} looks private or the site is asking Yuki to sign in. Try a public post/reel link.`
  if (/unsupported url|no suitable extractor|does not support/i.test(text)) return `Yuki’s downloader could not recognize that ${what} link. Try the direct post/reel URL, not a share redirect.`
  if (error?.code === 'BUSY' || /busy right now/i.test(text)) return 'Yuki is busy with other requests right now. Please try again in a minute.'
  if (/timed out|timeout|connection reset|http error 429|too many requests/i.test(text)) return `The site is responding slowly or rate-limiting Yuki. Please try again in a little bit.`
  if (/larger than|max-filesize|too large/i.test(text)) return `That ${what} is too big for Yuki. Try a shorter one.`
  return `Couldn’t open that ${what}. Please try a public link.`
}

// onError(error) lets the caller decide what to tell the user instead of this function replying.
async function sendVideoResult(sock, jid, message, url, startSecond, { quiet = false, fallbackUrl = null, onError = null } = {}) {
  let files
  try {
    if (!quiet) await sock.sendMessage(jid, { text: `Making your sticker from ${startSecond}s…` }, { quoted: message })
    try {
      files = await limited(() => makeVideoSticker(url, startSecond))
    } catch (firstError) {
      if (!fallbackUrl || fallbackUrl === url) throw firstError
      console.warn('Primary video source failed; trying the alternate source:', firstError.message)
      files = await limited(() => makeVideoSticker(fallbackUrl, startSecond))
    }
    const hadSound = await deliverVideoSticker(sock, jid, message, files)
    if (!hadSound && !quiet) await sock.sendMessage(jid, { text: 'That video has no usable sound, so I sent a silent sticker.' }, { quoted: message })
    return true
  } catch (error) {
    console.error('Video sticker error:', error.message)
    if (onError) onError(error)
    else if (!quiet) await sock.sendMessage(jid, { text: friendlyDownloadError(error, 'video') }, { quoted: message })
    return false
  } finally {
    if (files?.folder) await rm(files.folder, { recursive: true, force: true })
  }
}

// ---- -s sticker --------------------------------------------------------------
const START_PROMPT = 'From which second should the sticker start? Send a number (*0* = from the beginning, or *5*, *12*…) or *cancel* ✨'
const LINK_PROMPT = 'Send me the link now 🔗 (TikTok, YouTube, Instagram, picture link…) or say *cancel*.'

async function runLinkSticker(sock, jid, message, url, startSecond) {
  let firstError = null
  const ok = await sendVideoResult(sock, jid, message, url, startSecond, { onError: error => { firstError = error } })
  if (ok) return true
  try {
    const sticker = await makeStaticSticker(await downloadPageImage(url))
    await sock.sendMessage(jid, { sticker }, { quoted: message })
    return true
  } catch (error) {
    console.error('Link sticker failed:', error.message)
    await sock.sendMessage(jid, { text: firstError ? friendlyDownloadError(firstError, 'video') : 'Couldn’t get a picture or video from that link. Is it public?' }, { quoted: message })
    return false
  }
}

// A link arrived (from -s <link>, a reply, or the next message after bare -s).
async function linkToSticker(sock, jid, message, scope, url, startSecond, origin = null) {
  if (DIRECT_IMAGE_RE.test(url)) {
    try {
      const sticker = await makeStaticSticker(await downloadBuffer(url))
      await sock.sendMessage(jid, { sticker }, { quoted: message })
      pendingFlows.delete(scope)
      return true
    } catch (error) {
      console.warn('Direct image link failed, trying video/page:', error.message)
    }
  }
  if (startSecond == null) {
    setPending(scope, { stage: 'start', url, origin: origin ?? message })
    await sock.sendMessage(jid, { text: START_PROMPT }, { quoted: message })
    return 'wait'
  }
  pendingFlows.delete(scope)
  return runLinkSticker(sock, jid, message, url, startSecond)
}

async function handleSticker(sock, jid, message, args, scope) {
  const media = findMedia(message, jid)
  const startSecond = parseStart(args)

  if (media) {
    try {
      const buffer = await downloadMediaMessage(media.source, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
      if (media.kind === 'image') {
        const sticker = await makeStaticSticker(buffer)
        await sock.sendMessage(jid, { sticker }, { quoted: message })
        return true
      }
      const files = await limited(() => makeVideoStickerFromBuffer(buffer, startSecond ?? 0))
      try { await deliverVideoSticker(sock, jid, message, files) }
      finally { await rm(files.folder, { recursive: true, force: true }) }
      return true
    } catch (error) {
      console.error('Media sticker error:', error.message)
      await sock.sendMessage(jid, { text: 'I couldn’t convert that one. Try a shorter video or a smaller image.' }, { quoted: message })
      return false
    }
  }

  const url = resolveLink(message, args)
  if (url) return linkToSticker(sock, jid, message, scope, url, startSecond)

  const pending = getPending(scope)
  if (pending?.stage === 'start') {
    await sock.sendMessage(jid, { text: START_PROMPT }, { quoted: message })
    return 'wait'
  }
  setPending(scope, { stage: 'link', origin: message })
  await sock.sendMessage(jid, {
    text: `Send a photo/video/GIF with *-s* as the caption, or reply to one with *-s*.\n\nFor a link, ${LINK_PROMPT.charAt(0).toLowerCase()}${LINK_PROMPT.slice(1)}`
  }, { quoted: message })
  return 'wait'
}

// ---- -d audio ----------------------------------------------------------------
// Cleans a YouTube link (removes playlist/tracking junk, turns shorts/music/mobile links into a plain watch link).
function cleanYoutubeUrl(raw) {
  try {
    const url = new URL(raw)
    const host = url.hostname.toLowerCase().replace(/^(www|m|music)\./, '')
    let id = null
    if (host === 'youtu.be') id = url.pathname.split('/')[1]
    else if (host === 'youtube.com') {
      if (url.pathname === '/watch') id = url.searchParams.get('v')
      else {
        const m = url.pathname.match(/^\/(?:shorts|live|embed|v)\/([\w-]{11})/)
        if (m) id = m[1]
      }
    }
    if (id && /^[\w-]{11}$/.test(id)) return `https://www.youtube.com/watch?v=${id}`
  } catch { /* not a normal link, use it as it is */ }
  return raw
}

async function downloadAudio(target) {
  const folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-audio-'))
  try {
    const isLink = /^https?:\/\//i.test(target)
    const source = isLink ? cleanYoutubeUrl(target) : `ytsearch1:${target}`
    const common = [
      '--no-playlist', '--no-warnings', '--no-progress',
      '--max-filesize', `${MAX_AUDIO_MB}M`,
      '--socket-timeout', '15', '--retries', '3', '--fragment-retries', '3', '--concurrent-fragments', '4',
      '--ffmpeg-location', ffmpegPath || 'ffmpeg',
      '--write-info-json',
      // plain id-based file name: non-English titles (Sinhala/Tamil) can break file names
      '-o', path.join(folder, '%(id)s.%(ext)s')
    ]
    // Several ways, from fastest to most forgiving. YouTube blocks different player types at different times,
    // so ANY failure moves on to the next way (the old code only retried on a few exact error texts).
    const attempts = [
      ['-f', 'bestaudio[ext=m4a]/bestaudio/best'],
      ['--extractor-args', 'youtube:player_client=android_vr', '-f', 'bestaudio[ext=m4a]/bestaudio/best'],
      ['--extractor-args', 'youtube:player_client=ios,tv', '-f', 'bestaudio/best'],
      ['--extractor-args', 'youtube:player_client=web_safari,mweb', '-f', 'bestaudio/best'],
      ['-f', 'b', '-x', '--audio-format', 'm4a'] // last resort: take the whole video and pull the sound out
    ]
    let lastError
    for (const extra of attempts) {
      try {
        await runYtDlp([...extra, ...common, source], { timeoutMs: 240_000, okCodes: [0, 101] })
        const got = (await readdir(folder)).some(name => /\.(m4a|mp3|mp4|webm|opus|ogg|aac|wav|flac)$/i.test(name))
        if (!got) throw new Error('yt-dlp finished but no audio file was produced')
        lastError = null
        break
      } catch (error) {
        lastError = error
        if (/yt-dlp was not found|unsupported url|private video|this video is private|members-only|copyright/i.test(error.message)) break
        console.warn('Audio download attempt failed, trying another way:', error.message.slice(0, 140))
        for (const name of await readdir(folder)) await rm(path.join(folder, name), { force: true })
      }
    }
    if (lastError) throw lastError
    const names = await readdir(folder)
    const file = names.find(name => /\.(m4a|mp3|mp4|webm|opus|ogg|aac|wav|flac)$/i.test(name))
    if (!file) throw new Error('No audio found.')
    let title = 'audio'
    let duration = 0
    const infoName = names.find(name => /\.info\.json$/i.test(name))
    if (infoName) {
      try {
        const info = JSON.parse(await readFile(path.join(folder, infoName), 'utf8'))
        title = String(info.title || title)
        duration = Number(info.duration) || 0
      } catch {}
    }
    if (duration > MAX_AUDIO_MINUTES * 60) throw new Error(`No audio found (it is longer than ${MAX_AUDIO_MINUTES} minutes).`)
    let filePath = path.join(folder, file)
    if (!/\.(m4a|mp3)$/i.test(file)) {
      const converted = path.join(folder, 'converted.mp3')
      await run(ffmpegPath || 'ffmpeg', ['-y', '-i', filePath, '-vn', '-c:a', 'libmp3lame', '-b:a', '128k', converted], { timeoutMs: 120_000 })
      filePath = converted
    }
    if ((await stat(filePath)).size > MAX_AUDIO_MB * 1024 * 1024) throw new Error('The audio file is too large.')
    const isM4a = /\.m4a$/i.test(filePath)
    return { folder, filePath, title, ext: isM4a ? 'm4a' : 'mp3', mime: isM4a ? 'audio/mp4' : 'audio/mpeg' }
  } catch (error) {
    await rm(folder, { recursive: true, force: true })
    throw error
  }
}

// ---- -d (video / song) and -song (audio) --------------------------------------
const YT_DLP_CANDIDATES = [
  ['yt-dlp', []],
  ['py', ['-m', 'yt_dlp']],
  ['python', ['-m', 'yt_dlp']],
  ['python3', ['-m', 'yt_dlp']]
]
const MAX_VIDEO_MB = 50
const AUDIO_PREFIX_RE = /^(?:audio|mp3)(?:\s+|$)/i

function runCapture(executable, args, { timeoutMs = 60_000 } = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(executable, args, { stdio: ['ignore', 'pipe', 'pipe'], windowsHide: true, env: UTF8_ENV })
    let stdout = ''
    let stderr = ''
    child.stdout.on('data', chunk => {
      stdout += chunk.toString()
      if (stdout.length > 8_000_000) child.kill('SIGKILL')
    })
    child.stderr.on('data', chunk => {
      stderr += chunk.toString()
      if (stderr.length > 4000) stderr = stderr.slice(-4000)
    })
    const timer = setTimeout(() => child.kill('SIGKILL'), timeoutMs)
    child.on('error', error => {
      clearTimeout(timer)
      reject(error)
    })
    child.on('close', code => {
      clearTimeout(timer)
      if (code === 0) resolve(stdout)
      else reject(new Error(stderr.trim() || `${executable} exited with code ${code}`))
    })
  })
}

// yt-dlp needs a JavaScript runtime to solve YouTube's speed-throttle challenge. Without one, YouTube
// downloads crawl or fail. The bot already runs on Node.js, so hand that to yt-dlp, but only when this
// yt-dlp version knows the option (older versions keep working exactly as before).
let ytDlpExtraPromise = null
function getYtDlpExtraArgs() {
  ytDlpExtraPromise ??= (async () => [...await cookieArgs(), ...await jsRuntimeArgs()])()
  return ytDlpExtraPromise
}

// Instagram and some other posts are only visible when logged in. YTDLP_COOKIES holds a browser's
// cookies.txt (as text or base64), which yt-dlp then uses for every download.
async function cookieArgs() {
  let text = process.env.YTDLP_COOKIES?.trim()
  if (!text) return []
  if (!/\s/.test(text)) text = Buffer.from(text, 'base64').toString('utf8')
  const file = path.join(await mkdtemp(path.join(os.tmpdir(), 'yuki-cookies-')), 'cookies.txt')
  await writeFile(file, `${text}\n`, { mode: 0o600 })
  return ['--cookies', file]
}

async function jsRuntimeArgs() {
  for (const [exe, prefix] of YT_DLP_CANDIDATES) {
    try {
      const help = await runCapture(exe, [...prefix, '--help'], { timeoutMs: 25_000 })
      return /--js-runtimes/.test(help) ? ['--js-runtimes', `node:${process.execPath}`] : []
    } catch (error) {
      if (error.code === 'ENOENT') continue
      return []
    }
  }
  return []
}

async function checkYtDlpHealth() {
  for (const [exe, prefix] of YT_DLP_CANDIDATES) {
    try {
      const version = (await runCapture(exe, [...prefix, '--version'], { timeoutMs: 25_000 })).trim()
      const match = version.match(/^(\d{4})\.(\d{2})\.(\d{2})/)
      const age = match ? Math.floor((Date.now() - Date.UTC(Number(match[1]), Number(match[2]) - 1, Number(match[3]))) / 86_400_000) : null
      const extra = await getYtDlpExtraArgs()
      const usesNode = extra.includes('--js-runtimes')
      console.log(`yt-dlp ${version}${age != null ? ` (${age} days old)` : ''}${usesNode ? ' · using Node.js for YouTube' : ''}${extra.includes('--cookies') ? ' · with login cookies' : ''}`)
      if (age != null && age > 45) console.warn('⚠️  yt-dlp is old. YouTube changes often, so downloads get slow or fail. Update it: python -m pip install -U "yt-dlp[default]"')
      if (!usesNode) console.warn('⚠️  This yt-dlp has no --js-runtimes option, so YouTube may be throttled. Update it: python -m pip install -U "yt-dlp[default]"')
      return
    } catch (error) {
      if (error.code === 'ENOENT') continue
      console.warn('yt-dlp check failed:', error.message.slice(0, 160))
      return
    }
  }
  console.warn('⚠️  yt-dlp was not found. Downloads will not work. Install it: python -m pip install -U "yt-dlp[default]"')
}

async function ytDlpJson(args, options = {}) {
  const extra = await getYtDlpExtraArgs()
  for (const [exe, prefix] of YT_DLP_CANDIDATES) {
    try {
      return JSON.parse(await runCapture(exe, [...prefix, ...extra, ...args], options))
    } catch (error) {
      if (error.code === 'ENOENT') continue
      throw new Error(`yt-dlp failed: ${error.message}`)
    }
  }
  throw new Error('yt-dlp was not found. Install it with: python -m pip install -U yt-dlp')
}

function fmtDuration(seconds) {
  const total = Math.round(Number(seconds) || 0)
  if (!total) return null
  const h = Math.floor(total / 3600)
  const m = Math.floor((total % 3600) / 60)
  const s = total % 60
  return h ? `${h}:${String(m).padStart(2, '0')}:${String(s).padStart(2, '0')}` : `${m}:${String(s).padStart(2, '0')}`
}

function fmtCount(value) {
  const n = Number(value)
  if (!Number.isFinite(n) || n <= 0) return null
  if (n >= 1e9) return `${(n / 1e9).toFixed(1).replace(/\.0$/, '')}B`
  if (n >= 1e6) return `${(n / 1e6).toFixed(1).replace(/\.0$/, '')}M`
  if (n >= 1e3) return `${(n / 1e3).toFixed(1).replace(/\.0$/, '')}K`
  return String(n)
}

function fmtDate(raw) {
  const match = String(raw ?? '').match(/^(\d{4})(\d{2})(\d{2})$/)
  return match ? `${match[1]}-${match[2]}-${match[3]}` : null
}

// Search YouTube and pick the first result that fits the length limit.
async function findSong(query) {
  const data = await ytDlpJson(['--dump-single-json', '--flat-playlist', '--no-warnings', `ytsearch6:${query}`], { timeoutMs: 25_000 })
  const entries = (data.entries ?? []).filter(entry => entry && (entry.id || entry.url))
  if (!entries.length) {
    const error = new Error('No song found')
    error.code = 'NOT_FOUND'
    throw error
  }
  const limit = MAX_AUDIO_MINUTES * 60
  // Pick the result that looks most like the real song, not just the first video YouTube lists.
  const words = query.toLowerCase().split(/\s+/).filter(word => word.length > 1)
  const unwanted = /\b(reaction|react|reacts|cover|remix|slowed|reverb|8d|live|tutorial|karaoke|shorts?|status|edit|nightcore|instrumental|trailer|episode|podcast|interview|dance)\b/i
  const score = entry => {
    const title = String(entry.title ?? '').toLowerCase()
    const channel = String(entry.channel || entry.uploader || '').toLowerCase()
    let points = 0
    if (/- topic$/.test(channel) || /vevo/.test(channel)) points += 4
    if (/\b(official|audio|lyrics?|lyrical|music video)\b/.test(title)) points += 2
    points += words.filter(word => title.includes(word) || channel.includes(word)).length
    const match = title.match(unwanted)
    if (match && !words.includes(match[1].toLowerCase())) points -= 5
    const seconds = Number(entry.duration) || 0
    if (!seconds || seconds > limit) points -= 10
    else if (seconds < 60) points -= 6
    else if (seconds <= 600) points += 1
    return points
  }
  const pick = entries.map((entry, index) => ({ entry, index, points: score(entry) }))
    .sort((a, b) => b.points - a.points || a.index - b.index)[0].entry
  const id = pick.id
  const url = pick.webpage_url || (/^https?:\/\//i.test(pick.url ?? '') ? pick.url : `https://www.youtube.com/watch?v=${id}`)
  const isYoutubeId = typeof id === 'string' && /^[\w-]{11}$/.test(id)
  return {
    title: String(pick.title ?? query).replace(/\s+/g, ' ').trim(),
    artist: String(pick.channel || pick.uploader || '').replace(/\s*-\s*Topic$/i, '').trim() || null,
    duration: pick.duration ?? null,
    views: pick.view_count ?? null,
    uploadDate: pick.upload_date ?? null,
    url,
    thumbnail: isYoutubeId ? `https://i.ytimg.com/vi/${id}/hqdefault.jpg` : (pick.thumbnails?.at(-1)?.url ?? null)
  }
}

function songCaption(song) {
  const lines = [`🎵 *${song.title.slice(0, 200)}*`]
  if (song.artist) lines.push(`👤 ${song.artist}`)
  const duration = fmtDuration(song.duration)
  if (duration) lines.push(`⏱ ${duration}`)
  const views = fmtCount(song.views)
  if (views) lines.push(`👁 ${views} views`)
  const date = fmtDate(song.uploadDate)
  if (date) lines.push(`📅 ${date}`)
  lines.push(`🔗 ${song.url}`)
  lines.push('', '⬇️ Sending the audio…')
  return lines.join('\n')
}

async function downloadVideoFile(url) {
  const folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-dl-'))
  try {
    const resolved = await resolveSocialUrl(url)
    const candidates = [...new Set([resolved, url, ...facebookVariants(resolved)])]
    let lastError = null
    let names = []
    let videoName = null
    for (const candidate of candidates) {
      try {
        await runYtDlp([
          '--no-playlist', '--no-progress', '--no-warnings', '--max-filesize', `${MAX_VIDEO_MB}M`,
          '--socket-timeout', '15', '--retries', '2', '--fragment-retries', '2', '--concurrent-fragments', '4',
          '--user-agent', SOCIAL_UA,
          '--ffmpeg-location', ffmpegPath || 'ffmpeg',
          '--write-info-json',
          '-f', 'bv*+ba/b', '-S', 'vcodec:h264,res:720,acodec:m4a', // h264 needs no conversion
          '--merge-output-format', 'mp4',
          '-o', path.join(folder, 'video.%(ext)s'), candidate
        ], { timeoutMs: 180_000 })
        names = await readdir(folder)
        videoName = names.find(name => /^video\.(mp4|mkv|webm|mov|m4v)$/i.test(name))
        if (videoName) break
        lastError = new Error('The downloader did not produce a video file.')
      } catch (error) {
        lastError = error
        if (/yt-dlp was not found/i.test(error.message)) throw error
        console.warn('Video download failed for', candidate.slice(0, 80), '-', error.message.slice(0, 120))
        for (const name of await readdir(folder)) await rm(path.join(folder, name), { recursive: true, force: true })
      }
    }
    if (!videoName) {
      // read the page itself (public Facebook / Instagram / etc. posts)
      for (const candidate of candidates) {
        const direct = await scrapeVideoUrl(candidate)
        if (!direct) continue
        try {
          await downloadFileTo(direct, path.join(folder, 'video.mp4'), MAX_VIDEO_MB * 1024 * 1024)
          names = await readdir(folder)
          videoName = 'video.mp4'
          break
        } catch (error) { console.warn('Direct page video failed:', error.message.slice(0, 120)) }
      }
    }
    if (!videoName) throw lastError ?? new Error('The downloader did not produce a video file.')
    let info = {}
    const infoName = names.find(name => /\.info\.json$/i.test(name))
    if (infoName) {
      try { info = JSON.parse(await readFile(path.join(folder, infoName), 'utf8')) } catch {}
    }
    return { folder, filePath: path.join(folder, videoName), info }
  } catch (error) {
    await rm(folder, { recursive: true, force: true })
    throw error
  }
}

// WhatsApp plays H.264 + AAC in an mp4. Convert only when the download is something else.
async function ensureWhatsAppMp4(result) {
  const { info, filePath, folder } = result
  const isMp4 = /\.mp4$/i.test(filePath)
  const codec = String(info.vcodec ?? '')
  const badCodec = codec && codec !== 'none' && !/^(avc|h264)/i.test(codec)
  if (isMp4 && !badCodec) return filePath
  const output = path.join(folder, 'wa-video.mp4')
  await run(ffmpegPath || 'ffmpeg', [
    '-y', '-i', filePath,
    '-vf', 'scale=trunc(iw/2)*2:trunc(ih/2)*2',
    '-c:v', 'libx264', '-preset', 'veryfast', '-crf', '27', '-pix_fmt', 'yuv420p',
    '-c:a', 'aac', '-b:a', '128k', '-movflags', '+faststart', output
  ], { timeoutMs: 180_000 })
  return output
}

async function sendVideoDownload(sock, jid, message, url) {
  let result
  try {
    result = await limited(() => downloadVideoFile(url))
    const filePath = await ensureWhatsAppMp4(result)
    if ((await stat(filePath)).size > MAX_VIDEO_MB * 1024 * 1024) throw new Error(`Video is larger than ${MAX_VIDEO_MB} MB`)
    const video = await readFile(filePath)
    await sock.sendMessage(jid, { video, mimetype: 'video/mp4' }, { quoted: message })
    return true
  } catch (error) {
    console.error('Video download error:', error.message)
    // Photo posts (TikTok slideshows, Instagram photos…) have no video: send the picture instead.
    if (/no video|no formats|requested format|unsupported url|no suitable|did not produce/i.test(error.message)) {
      try {
        const image = await downloadPageImage(url)
        await sock.sendMessage(jid, { image }, { quoted: message })
        return true
      } catch {}
    }
    await sock.sendMessage(jid, { text: friendlyDownloadError(error, 'video') }, { quoted: message })
    return false
  } finally {
    if (result?.folder) await rm(result.folder, { recursive: true, force: true })
  }
}

async function sendAudioDownload(sock, jid, message, target, isLink) {
  await sock.sendMessage(jid, { text: isLink ? 'Downloading that audio… 🎧' : `Searching for “${target.slice(0, 80)}”… 🎧` }, { quoted: message })
  let result
  try {
    let song = null
    let source = target
    let audioJob
    if (!isLink) {
      try { song = await findSong(target) }
      catch (error) {
        if (error.code === 'NOT_FOUND') throw error
        console.warn('Song search failed, downloading the first search result directly:', error.message)
      }
      if (song?.duration && song.duration > MAX_AUDIO_MINUTES * 60) {
        await sock.sendMessage(jid, { text: `That one is longer than ${MAX_AUDIO_MINUTES} minutes, so Yuki can’t send it. Try another version.` }, { quoted: message })
        return false
      }
      if (song) source = song.url
    }
    // Start downloading right away. If the picked video fails, retry with a plain YouTube search for the name.
    audioJob = limited(() => downloadAudio(source).catch(error => {
      if (isLink || source === target) throw error
      console.warn('Picked song failed, retrying with a direct search:', error.message)
      return downloadAudio(target)
    }))
    audioJob.catch(() => {})
    const thumbJob = song?.thumbnail ? downloadBuffer(song.thumbnail).catch(() => null) : Promise.resolve(null)
    result = await audioJob
    const thumb = await thumbJob
    const audio = await readFile(result.filePath)
    const title = (song?.title || result.title).replace(/\s+/g, ' ').trim()
    const name = title.replace(/[\\/:*?"<>|]+/g, '').trim().slice(0, 100) || 'audio'
    const fileName = `${name}.${result.ext}`
    {
      // normal messages: details picture (YouTube image as a real image), then the audio
      const info = [`*${title.slice(0, 200)}*`]
      const meta = [song?.artist, fmtDuration(song?.duration)].filter(Boolean).join('  •  ')
      if (meta) info.push(meta)
      // WhatsApp can't put a picture and a playable song in ONE message, so the song replies to the banner:
      // the banner shows right above the audio and they read as one unit.
      let banner = null
      if (thumb) banner = await sock.sendMessage(jid, { image: thumb, caption: info.join('\n') }, { quoted: message }).catch(() => null)
      if (!banner) banner = await sock.sendMessage(jid, { text: info.join('\n') }, { quoted: message }).catch(() => null)
      await sock.sendMessage(jid, { audio, mimetype: result.mime, ptt: false, fileName }, { quoted: banner ?? message })
    }
    return true
  } catch (error) {
    console.error('Audio download error:', error.message)
    if (error.code === 'NOT_FOUND') {
      await sock.sendMessage(jid, { text: `I couldn’t find a song called “${target.slice(0, 80)}”. Try adding the artist name.` }, { quoted: message })
    } else {
      await sock.sendMessage(jid, { text: friendlyDownloadError(error, 'audio') }, { quoted: message })
    }
    return false
  } finally {
    if (result?.folder) await rm(result.folder, { recursive: true, force: true })
  }
}

// ---- .sfx: search public soundboards and send a short sound effect -------------
const SFX_MAX_BYTES = 12 * 1024 * 1024
const SFX_MAX_SECONDS = 20
function decodeHtml(value) {
  return String(value ?? '').replace(/&amp;/g, '&').replace(/&#x([\da-f]+);/gi, (_, hex) => String.fromCodePoint(parseInt(hex, 16)))
    .replace(/&#(\d+);/g, (_, n) => String.fromCodePoint(Number(n))).replace(/&quot;/g, '"').replace(/&#39;|&apos;/g, "'").replace(/&lt;/g, '<').replace(/&gt;/g, '>')
}
function extractMyInstants(html) {
  const found = []
  // each result is a <div class="instant ..."> block; the sound path may be in onclick or onmousedown depending on the page version
  const blocks = html.split(/<div[^>]*class="instant[\s"]/i).slice(1)
  for (const card of blocks) {
    const sound = card.match(/(\/media\/sounds\/[^'"\s)<>]+?\.(?:mp3|wav|ogg|m4a))/i)?.[1]
    const link = card.match(/<a\b[^>]*class="instant-link[^"]*"[^>]*>([\s\S]*?)<\/a>/i)
    const title = link?.[1] ?? card.match(/title="Play ([^"]+?) sound"/i)?.[1]
    const pagePath = link?.[0].match(/href="([^"]+)"/i)?.[1]
    if (!sound || !title) continue
    try {
      found.push({ title: decodeHtml(title.replace(/<[^>]+>/g, '')).trim(), url: new URL(sound, 'https://www.myinstants.com').href, source: 'MyInstants', page: pagePath ? new URL(pagePath, 'https://www.myinstants.com').href : 'https://www.myinstants.com/en/search/' })
    } catch { /* bad link, skip */ }
  }
  return found
}
function extractSoundButtons(html, query) {
  const found = []
  // Search pages embed the result list as JSON data in Next.js page state.
  const pattern = /\\"name\\":\\"((?:[^\\\\]|\\\\.)*?)\\",\\"sound_file\\":\\"(https?:[^\\"]+?)\\"/g
  for (const match of html.matchAll(pattern)) {
    const title = match[1].replace(/\\\\"/g, '"').replace(/\\\\u([\da-f]{4})/gi, (_, hex) => String.fromCharCode(parseInt(hex, 16)))
    const url = match[2].replace(/\\\\u0026/g, '&').replace(/\\\\\//g, '/')
    if (/\.(?:mp3|wav|ogg|m4a)(?:\?|$)/i.test(url)) found.push({ title, url, source: 'SoundButtons', page: `https://soundbuttons.com/search/${encodeURIComponent(query.toLowerCase().trim().replace(/\s+/g, '-'))}` })
  }
  return found
}
async function readBoundedAudio(response) {
  const declaredSize = Number(response.headers.get('content-length') || 0)
  if (declaredSize > SFX_MAX_BYTES) throw new Error('Sound file exceeds the download size limit.')
  const chunks = []
  let size = 0
  for await (const chunk of response.body) {
    size += chunk.length
    if (size > SFX_MAX_BYTES) throw new Error('Sound file exceeds the download size limit.')
    chunks.push(Buffer.from(chunk))
  }
  return Buffer.concat(chunks)
}

async function searchSoundEffects(query) {
  const encoded = encodeURIComponent(query)
  const slug = encodeURIComponent(query.toLowerCase().trim().replace(/\s+/g, '-'))
  const headers = { 'user-agent': 'Mozilla/5.0 (compatible; YukiBot/1.0)' }
  const pages = await Promise.allSettled([
    fetch(`https://www.myinstants.com/en/search/?name=${encoded}`, { headers, signal: AbortSignal.timeout(15_000) }).then(async response => {
      if (!response.ok) throw new Error(`MyInstants HTTP ${response.status}`)
      return extractMyInstants(await response.text())
    }),
    fetch(`https://soundbuttons.com/search/${slug}`, { headers, signal: AbortSignal.timeout(15_000) }).then(async response => {
      if (!response.ok) throw new Error(`SoundButtons HTTP ${response.status}`)
      return extractSoundButtons(await response.text(), query)
    })
  ])
  const all = pages.flatMap(result => result.status === 'fulfilled' ? result.value : [])
  const FILLER = new Set(['sound', 'sounds', 'sfx', 'effect', 'effects', 'meme', 'audio', 'song', 'music', 'button'])
  const norm = value => String(value ?? '').toLowerCase().replace(/[^\p{L}\p{N} ]/gu, ' ').replace(/\s+/g, ' ').trim()
  const wanted = norm(query)
  let words = wanted.split(' ').filter(word => word && !FILLER.has(word))
  if (!words.length) words = wanted.split(' ').filter(Boolean)
  const core = words.join(' ')
  const unique = [...new Map(all.map(item => [item.url, item])).values()]
  const ranked = unique.map((item, index) => {
    const titleWords = norm(item.title).split(' ').filter(word => word && !FILLER.has(word))
    const coreTitle = titleWords.join(' ')
    const hits = words.filter(word => titleWords.some(t => t === word || t.startsWith(word))).length
    const whole = hits === words.length
    let points = hits * 10
    if (whole) points += 30
    if (coreTitle === core) points += 100 // exact title
    else if (coreTitle.includes(core)) points += 40 - Math.min(20, Math.max(0, titleWords.length - words.length) * 4)
    points -= index * 0.4 // sites list the most popular first
    return { ...item, points: hits ? points : 0, all: whole }
  }).filter(item => item.points > 0).sort((a, b) => b.points - a.points)
  // Best full matches first, then partial matches, so the menu always has a proper list (not just one result).
  const complete = ranked.filter(item => item.all)
  const partial = ranked.filter(item => !item.all)
  const merged = [...complete, ...partial]
  if (merged.length >= 3) return merged.slice(0, 12)
  // Very few word matches: fill the list with the sites' own top results for this search so it is never nearly empty.
  const extra = unique.filter(item => !merged.includes(item) && !merged.some(m => m.url === item.url))
  return [...merged, ...extra].slice(0, 12)
}
const sfxMenus = new Map() // menu message id -> { results, query, at }

async function sendSfxResult(sock, jid, quoted, selected, results) {
  let folder
  try {
    const ordered = [selected, ...results.filter(item => item !== selected)]
    let chosen = null
    let buffer = null
    for (const result of ordered) {
      try {
        const soundUrl = new URL(result.url)
        const allowedHost = soundUrl.hostname === 'www.myinstants.com' || soundUrl.hostname === 'api-v6.soundbuttons.com'
        if (!allowedHost || !/^https?:$/.test(soundUrl.protocol)) continue
        const response = await fetch(soundUrl, { headers: { 'user-agent': 'Mozilla/5.0 (compatible; YukiBot/1.0)' }, signal: AbortSignal.timeout(20_000) })
        if (!response.ok) continue
        const data = await readBoundedAudio(response)
        if (!data.length) continue
        chosen = result
        buffer = data
        break
      } catch (error) { console.warn('Sound effect download candidate failed:', error.message) }
    }
    if (!chosen || !buffer) { await sock.sendMessage(jid, { text: 'I could not download that sound. Pick another number.' }, { quoted }); return false }
    folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-sfx-'))
    const input = path.join(folder, 'source-audio')
    const output = path.join(folder, 'sound-effect.mp3')
    await writeFile(input, buffer)
    await run(ffmpegPath || 'ffmpeg', ['-y', '-i', input, '-t', String(SFX_MAX_SECONDS), '-vn', '-ac', '2', '-ar', '44100', '-c:a', 'libmp3lame', '-b:a', '128k', output], { timeoutMs: 45_000 })
    const audio = await readFile(output)
    const title = chosen.title.replace(/\s+/g, ' ').trim().slice(0, 100) || 'Sound effect'
    const sfxName = `${title.replace(/[\\/:*?"<>|]+/g, '').slice(0, 70) || 'sound-effect'}.mp3`
    await sock.sendMessage(jid, { audio, mimetype: 'audio/mpeg', ptt: false, fileName: sfxName }, { quoted })
    return true
  } catch (error) {
    console.error('SFX send failed:', error.message)
    await sock.sendMessage(jid, { text: 'Sound-effect download is having trouble right now. Try again in a little bit.' }, { quoted }).catch(() => {})
    return false
  } finally { if (folder) await rm(folder, { recursive: true, force: true }) }
}

async function handleSfx(sock, jid, message, query) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  let raw = query.trim().replace(/^list\s+/i, '')
  const choice = raw.match(/\s#(\d{1,2})$/)
  if (choice) raw = raw.slice(0, choice.index)
  const clean = raw.trim().slice(0, 80)
  if (!clean) { await reply('*SOUND EFFECTS*\n\n*.sfx vine boom*  shows the results, reply to the list with a number\n*.sfx vine boom #2*  sends result number 2 straight away'); return false }
  try {
    const results = (await searchSoundEffects(clean)).slice(0, 10)
    console.log(`SFX “${clean}”:`, results.map(item => `${item.title} [${item.source}] ${Math.round(item.points)}`))
    if (!results.length) { await reply(`No matching sound effects found for “${clean}”. Try a shorter search.`); return false }
    if (choice) {
      const picked = results[Math.min(Number(choice[1]), results.length) - 1] ?? results[0]
      return sendSfxResult(sock, jid, message, picked, results)
    }
    const menu = await sock.sendMessage(jid, { text: `*Sound results for “${clean}”*\n\n${results.map((item, i) => `${i + 1}. ${item.title.slice(0, 60)}`).join('\n')}\n\nReply to this message with a number to get the sound.` }, { quoted: message })
    if (menu?.key?.id) {
      sfxMenus.set(menu.key.id, { results, query: clean, at: Date.now() })
      while (sfxMenus.size > 40) sfxMenus.delete(sfxMenus.keys().next().value)
    }
    return true
  } catch (error) {
    console.error('SFX search failed:', error.message)
    await reply('Sound-effect search is having trouble right now. Try again in a little bit.')
    return false
  }
}

// Called for every incoming message: if it is a number sent as a reply to a sound menu, send that sound.
async function handleSfxReply(sock, jid, message, text) {
  if (!sfxMenus.size || !/^\d{1,2}$/.test(text)) return false
  const ctx = contextOf(message.message)
  const menu = ctx?.stanzaId ? sfxMenus.get(ctx.stanzaId) : null
  if (!menu) return false
  if (Date.now() - menu.at > 20 * 60_000) { sfxMenus.delete(ctx.stanzaId); return false }
  const number = Number(text)
  if (number < 1 || number > menu.results.length) {
    await sock.sendMessage(jid, { text: `Pick a number from 1 to ${menu.results.length}.` }, { quoted: message })
    return true
  }
  await limited(() => sendSfxResult(sock, jid, message, menu.results[number - 1], menu.results)).catch(() => {})
  return true
}

// -d <link>   → video      -d <song name> → song details + audio      -song <name or link> → audio only
async function handleDownload(sock, jid, message, args, scope, mode = 'auto') {
  let cleaned = args.replace(/^["“”']+|["“”']+$/g, '').trim()
  let audioOnly = mode === 'audio'
  if (AUDIO_PREFIX_RE.test(cleaned)) {
    audioOnly = true
    cleaned = cleaned.replace(AUDIO_PREFIX_RE, '').trim()
  }
  const pending = getPending(scope)
  const target = extractUrls(cleaned)[0] ?? (cleaned || resolveLink(message, '') || (pending?.stage === 'start' ? pending.url : null))
  if (!target) {
    await sock.sendMessage(jid, {
      text: 'Use *-d <link>* for a video (TikTok, Instagram, Facebook, X, YouTube…) or *-d song name* for a song with its details ✨\nFor audio from a link: *-song <link>*'
    }, { quoted: message })
    return false
  }
  pendingFlows.delete(scope)
  const isLink = /^https?:\/\//i.test(target)
  if (isLink && !audioOnly) return sendVideoDownload(sock, jid, message, target)
  return sendAudioDownload(sock, jid, message, target, isLink)
}

// ---- Pinterest ---------------------------------------------------------------
const isPinImage = pin => {
  try { return pin.imageUrl && new URL(pin.imageUrl).hostname.endsWith('pinimg.com') }
  catch { return false }
}

const shuffled = list => {
  const copy = [...list]
  for (let i = copy.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1))
    ;[copy[i], copy[j]] = [copy[j], copy[i]]
  }
  return copy
}

// Pinterest searches are slow (a few seconds), so remember each search for 10 minutes.
const scrapeCache = new Map()
async function scrapeCached(query, max, videos) {
  const key = `${videos ? 'v' : 'i'}|${max}|${query.toLowerCase()}`
  const hit = scrapeCache.get(key)
  if (hit && Date.now() - hit.at < 10 * 60_000) return hit.pins
  const pins = await scrape(query, { max, videos, log: () => {} })
  scrapeCache.set(key, { pins, at: Date.now() })
  while (scrapeCache.size > 40) scrapeCache.delete(scrapeCache.keys().next().value)
  return pins
}

async function handleGetPictures(sock, jid, message, query) {
  const cleanQuery = query.trim().slice(0, 100)
  if (!cleanQuery) {
    await sock.sendMessage(jid, { text: 'Try *-get pic cats* or *-get pic Mika anime*.' }, { quoted: message })
    return false
  }
  await sock.sendMessage(jid, { text: `Searching Pinterest for “${cleanQuery}” pictures…` }, { quoted: message })
  try {
    const seen = new Set()
    const pins = shuffled((await scrapeCached(cleanQuery, 15, false)).filter(isPinImage))
      .filter(pin => !seen.has(pin.imageUrl) && seen.add(pin.imageUrl))
      .slice(0, 8)
    // download all candidates at the same time, then send the first five that worked
    const downloads = await Promise.allSettled(pins.map(pin => downloadBuffer(pin.imageUrl)))
    const images = downloads.filter(item => item.status === 'fulfilled').map(item => item.value).slice(0, 5)
    if (!images.length) {
      await sock.sendMessage(jid, { text: `I couldn’t get public Pinterest pictures for “${cleanQuery}”. Try another search.` }, { quoted: message })
      return false
    }
    for (let i = 0; i < images.length; i++) {
      await sock.sendMessage(jid, { image: images[i], caption: `${cleanQuery} • Pinterest ${i + 1}/${images.length}` }, { quoted: message })
    }
    return true
  } catch (error) {
    console.error('Pinterest picture search failed:', error.message)
    await sock.sendMessage(jid, { text: 'Pinterest search is having trouble right now. Try again in a little bit.' }, { quoted: message })
    return false
  }
}

async function handlePinterest(sock, jid, message, args) {
  const videoMode = /^video\s+/i.test(args)
  const query = videoMode ? args.replace(/^video\s+/i, '').trim() : args.trim()
  if (!query) {
    await sock.sendMessage(jid, { text: 'Use -p cats or -p video cats.' }, { quoted: message })
    return false
  }
  await sock.sendMessage(jid, { text: videoMode ? `Searching Pinterest for “${query}” videos…` : `Searching Pinterest for “${query}” pictures…` }, { quoted: message })
  try {
    const pins = await scrapeCached(query, videoMode ? 14 : 12, videoMode)

    if (videoMode) {
      const videoPins = shuffled(pins.filter(pin => pin.isVideo && (pin.video?.url || pin.url))).slice(0, PINTEREST_VIDEO_COUNT * 3)
      if (!videoPins.length) {
        await sock.sendMessage(jid, { text: 'Couldn’t find any public videos for that search. Try another one.' }, { quoted: message })
        return false
      }
      // PINTEREST_VIDEO_COUNT videos are made at the same time and each sticker is sent the moment it is ready.
      // If one fails, the next pin is tried. The direct video file goes straight into ffmpeg (fast);
      // the pin page (slow yt-dlp) is only the backup.
      const queue = [...videoPins]
      let sent = 0
      let inFlight = 0
      const worker = async () => {
        for (;;) {
          if (sent + inFlight >= PINTEREST_VIDEO_COUNT) return
          const pin = queue.shift()
          if (!pin) return
          const direct = pin.video?.url
          const page = pin.url
          const primary = direct && DIRECT_MEDIA_RE.test(direct) ? direct : (page || direct)
          const fallback = primary === direct ? page : direct
          inFlight++
          let ok = false
          try {
            ok = await sendVideoResult(sock, jid, message, primary, 0, { quiet: true, fallbackUrl: fallback && fallback !== primary ? fallback : null })
          } finally {
            inFlight--
          }
          if (ok) sent++
        }
      }
      await Promise.all(Array.from({ length: PINTEREST_VIDEO_COUNT }, worker))
      if (!sent) await sock.sendMessage(jid, { text: 'Pinterest returned some videos, but none would open. Try a different search.' }, { quoted: message })
      return sent > 0
    }

    const seen = new Set()
    const imagePins = shuffled(pins.filter(isPinImage))
      .filter(pin => !seen.has(pin.imageUrl) && seen.add(pin.imageUrl))
      .slice(0, 8)
    if (!imagePins.length) {
      await sock.sendMessage(jid, { text: 'No public Pinterest images were found for that search.' }, { quoted: message })
      return false
    }
    // download and convert everything at the same time, then send in order
    const made = await Promise.allSettled(imagePins.map(async pin => makeStaticSticker(await downloadBuffer(pin.imageUrl))))
    const stickers = made.filter(item => item.status === 'fulfilled').map(item => item.value).slice(0, 6)
    for (const sticker of stickers) {
      await sock.sendMessage(jid, { sticker }, { quoted: message })
      await new Promise(resolve => setTimeout(resolve, 250))
    }
    if (!stickers.length) await sock.sendMessage(jid, { text: 'Pinterest found results, but I could not download them.' }, { quoted: message })
    return stickers.length > 0
  } catch (error) {
    console.error('Pinterest search error:', error.message)
    await sock.sendMessage(jid, { text: 'Couldn’t search Pinterest just now. Please try again in a little bit.' }, { quoted: message })
    return false
  }
}

// ---- wrong commands -----------------------------------------------------------
const KNOWN_COMMANDS = ['s', 'sticker', 'd', 'dl', 'download', 'video', 'song', 'play', 'mp3', 'audio', 'help', 'menu', 'take', 'anime', 'whatanime',
  'clip', 'cut', 'shazam', 'findsong', 'ai', 'ask', 'toimg', 'toimage', 'game', 'games', 'endgame', 'stopgame', 'trivia', 'emoji', 'math', 'answer', 'hangman', 'guess', 'ttt', 'tictactoe',
  'check', 'number', 'owner', 'creator', 'dev', 'ping', 'st', 'status', 'autostatus', 'addreact', 'sfx', 'sound', 'get', 'p', 'pinterest', 'antidelete', 'antiedit', 'vv', 'vv2', 'mode', 'block', 'unblock', 'setbio', 'setpp', 'join', 'leave', 'groups', 'bc', 'broadcast', 'stats', 'offline', 'online',
  'fx', 'effect', 'tts', 'tr', 'translate', 'ss', 'screenshot', 'weather', 'info', 'about', 'setinfo', 'brat', 'lyrics', 'lyric', 'poll', 'remind', 'pp', 'dp', 'tomp3', 'toaudio', 'imagine', 'art', 'summary', 'recap', 'meme', 'rank', 'level', 'top', 'leaderboard', 'graph', 'plot', 'see', 'hear', 'infomode', 'aistatus',
  'ranks', 'tiers', 'giveaway', 'inactive', 'afk', 'qr', 'calc', 'define', 'dict', 'wiki', 'currency', 'convert', 'yt', 'ytsearch']

// Typo distance where swapping two neighbouring letters ("hlep" → "help") counts as ONE mistake.
function editDistance(a, b) {
  const d = Array.from({ length: a.length + 1 }, (_, i) => [i, ...new Array(b.length).fill(0)])
  for (let j = 0; j <= b.length; j++) d[0][j] = j
  for (let i = 1; i <= a.length; i++) {
    for (let j = 1; j <= b.length; j++) {
      const cost = a[i - 1] === b[j - 1] ? 0 : 1
      d[i][j] = Math.min(d[i - 1][j] + 1, d[i][j - 1] + 1, d[i - 1][j - 1] + cost)
      if (i > 1 && j > 1 && a[i - 1] === b[j - 2] && a[i - 2] === b[j - 1]) d[i][j] = Math.min(d[i][j], d[i - 2][j - 2] + 1)
    }
  }
  return d[a.length][b.length]
}

function closestCommand(name) {
  if (name.length < 3) return null
  const limit = name.length <= 4 ? 1 : 2
  let best = null
  let bestDistance = Infinity
  for (const candidate of [...KNOWN_COMMANDS, ...GROUP_COMMANDS]) {
    if (candidate.length < 3) continue
    const distance = editDistance(name, candidate)
    if (distance < bestDistance) {
      best = candidate
      bestDistance = distance
    }
  }
  return bestDistance <= limit ? best : null
}

// Anything typed like a command (. ! -) that Yuki does not know gets a ❓ reaction (and a sticker reaction).
// A close match gets a "did you mean" hint. Groups stay quiet unless there is a close match, so ".com"
// or ".ok" in normal chat does not make Yuki spam the group.
async function handleUnknownCommand(sock, jid, message, command) {
  const name = command.name
  if (/^\d+$/.test(name)) return // ".5" is just a number, not a command
  const prefix = textOf(message).match(/[.!-]/)?.[0] ?? '-'
  const working = react(sock, message, '❓')
  const suggestion = closestCommand(name)
  if (suggestion) {
    await sock.sendMessage(jid, { text: `*${prefix}${name}* isn’t a command. Did you mean *-${suggestion}*? Send *-help* to see everything.` }, { quoted: message })
  } else if (!isGroup(jid)) {
    await sock.sendMessage(jid, { text: `Unknown command *${name}*. Send *-help* to see all commands.` }, { quoted: message })
  }
  await working
  if (suggestion || !isGroup(jid)) void sendStickerReaction(sock, message, 'wrong')
}

// ---- "message via ad" cards: used for anti-delete, anti-edit and stats -----------
// Set to false if a phone does not show the cards: the same text is then sent as a normal message.
const AD_CARDS = true
const quoteLines = value => String(value).split('\n').map(line => `> ${line}`).join('\n')
let adThumbCache

async function makeAdThumb(buffer, width = 160) {
  const folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-adthumb-'))
  try {
    const input = path.join(folder, 'in')
    const output = path.join(folder, 'thumb.jpg')
    await writeFile(input, buffer)
    await run(ffmpegPath || 'ffmpeg', ['-y', '-i', input, '-vf', `scale=${width}:-2`, '-frames:v', '1', '-q:v', '6', output], { timeoutMs: 20_000 })
    return await readFile(output)
  } finally {
    await rm(folder, { recursive: true, force: true })
  }
}

async function getAdThumb() {
  if (adThumbCache !== undefined) return adThumbCache
  let thumb = await getCardThumb()
  if (!thumb) {
    const image = [...helpImageBufferCache.values()].at(-1)
    if (image) thumb = await makeAdThumb(image).catch(() => null)
  }
  if (thumb) adThumbCache = thumb // when no picture exists yet, try again next time
  return thumb ?? null
}

async function sendAdText(sock, jid, text, { title = BOT_NAME, body = '', mentions, quoted } = {}) {
  const content = { text, ...(mentions?.length ? { mentions } : {}) }
  const options = quoted ? { quoted } : undefined
  if (AD_CARDS) {
    try {
      const thumbnail = await getAdThumb()
      await sock.sendMessage(jid, {
        ...content,
        contextInfo: {
          externalAdReply: {
            title, body, mediaType: 1, showAdAttribution: true, sourceUrl: HELP_LINK_URL,
            ...(thumbnail ? { thumbnail } : {})
          }
        }
      }, options)
      return true
    } catch (error) { console.warn('Ad card failed, sending a normal message:', error.message) }
  }
  await sock.sendMessage(jid, content, options)
  return true
}

// ---- extra commands: -fx (voice/video effects), -tts, -tr, -ss, -weather, -roast, -rizz, -fact ----
const EXTRA_COMMANDS = new Set(['fx', 'effect', 'tts', 'tr', 'translate', 'ss', 'screenshot', 'weather'])
const LANGS = {
  en: 'en', english: 'en', si: 'si', sinhala: 'si', ta: 'ta', tamil: 'ta', hi: 'hi', hindi: 'hi', ja: 'ja', japanese: 'ja',
  ko: 'ko', korean: 'ko', es: 'es', spanish: 'es', fr: 'fr', french: 'fr', de: 'de', german: 'de', ar: 'ar', arabic: 'ar',
  id: 'id', indonesian: 'id', zh: 'zh-CN', chinese: 'zh-CN', ru: 'ru', russian: 'ru', pt: 'pt', portuguese: 'pt',
  tr: 'tr', turkish: 'tr', it: 'it', italian: 'it', th: 'th', thai: 'th', ms: 'ms', malay: 'ms', bn: 'bn', bengali: 'bn', ur: 'ur', urdu: 'ur'
}
const AUDIO_FX = {
  bass: 'bass=g=16',
  nightcore: 'asetrate=44100*1.25,aresample=44100',
  slow: 'asetrate=44100*0.8,aresample=44100',
  fast: 'atempo=1.5',
  deep: 'asetrate=44100*0.78,aresample=44100,atempo=1.28',
  chipmunk: 'asetrate=44100*1.5,aresample=44100,atempo=0.6667',
  robot: "afftfilt=real='hypot(re,im)*sin(0)':imag='hypot(re,im)*cos(0)':win_size=512:overlap=0.75",
  echo: 'aecho=0.8:0.9:500|1000:0.5|0.3',
  reverse: 'areverse',
  '8d': 'apulsator=hz=0.125',
  loud: 'volume=3,acompressor',
  telephone: 'highpass=f=500,lowpass=f=3000'
}
const VIDEO_FX = {
  mirror: 'hflip', flip: 'vflip', gray: 'hue=s=0', negative: 'negate', blur: 'boxblur=8:2',
  glitch: 'noise=alls=45:allf=t,hue=h=20*t', reverse: 'reverse', slowmo: 'setpts=2*PTS', speedup: 'setpts=0.5*PTS'
}
const FX_LIST = `*VOICE AND VIDEO EFFECTS*\n\nReply to a voice note, song or video with *-fx <effect>*\n\n*Sound :* ${Object.keys(AUDIO_FX).join(', ')}\n*Video :* ${Object.keys(VIDEO_FX).join(', ')}\n\nExample: reply to a voice note with *-fx deep*`

async function handleFx(sock, jid, message, args) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  const effect = args.trim().toLowerCase()
  const isAudioFx = effect in AUDIO_FX
  const isVideoFx = effect in VIDEO_FX
  if (!isAudioFx && !isVideoFx) { await reply(FX_LIST); return false }
  const ctx = contextOf(message.message)
  const own = unwrap(message.message)
  const quotedNode = ctx?.quotedMessage ? unwrap(ctx.quotedMessage) : null
  const hasMedia = node => node && (node.audioMessage || node.videoMessage)
  const node = hasMedia(own) ? own : quotedNode
  if (!hasMedia(node)) { await reply('Reply to a voice note, song or video with *-fx <effect>*.'); return false }
  const isVideo = Boolean(node.videoMessage)
  if (!isVideo && !isAudioFx) { await reply(`*${effect}* is a video effect. Reply to a video, or pick a sound effect: ${Object.keys(AUDIO_FX).join(', ')}`); return false }
  const source = node === own ? message : quotedSource(jid, ctx)
  const folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-fx-'))
  try {
    const buffer = await downloadMediaMessage(source, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
    const input = path.join(folder, 'in.bin')
    await writeFile(input, buffer)
    const ffmpeg = ffmpegPath || 'ffmpeg'
    if (isVideo) {
      const output = path.join(folder, 'out.mp4')
      const slowOrFast = effect === 'slowmo' ? ',atempo=0.5' : effect === 'speedup' ? ',atempo=2' : ''
      const videoFilter = isVideoFx ? VIDEO_FX[effect] : null
      const audioFilter = isAudioFx ? AUDIO_FX[effect] : effect === 'reverse' ? 'areverse' : slowOrFast ? slowOrFast.slice(1) : null
      await limited(() => run(ffmpeg, [
        '-y', '-i', input, '-t', '60',
        ...(videoFilter ? ['-vf', `${videoFilter},scale=trunc(iw/2)*2:trunc(ih/2)*2,format=yuv420p`] : ['-vf', 'scale=trunc(iw/2)*2:trunc(ih/2)*2,format=yuv420p']),
        ...(audioFilter ? ['-af', `aresample=44100,${audioFilter}`] : []),
        '-c:v', 'libx264', '-preset', 'veryfast', '-crf', '27', '-c:a', 'aac', '-b:a', '128k', '-movflags', '+faststart', output
      ], { timeoutMs: 180_000 }))
      await sock.sendMessage(jid, { video: await readFile(output), mimetype: 'video/mp4' }, { quoted: message })
      return true
    }
    const voice = Boolean(node.audioMessage.ptt)
    const output = path.join(folder, voice ? 'out.ogg' : 'out.mp3')
    await limited(() => run(ffmpeg, [
      '-y', '-i', input, '-t', '300', '-vn', '-af', `aresample=44100,${AUDIO_FX[effect]}`,
      ...(voice ? ['-c:a', 'libopus', '-b:a', '48k', '-ac', '1', '-ar', '48000'] : ['-c:a', 'libmp3lame', '-b:a', '128k'])
      , output
    ], { timeoutMs: 180_000 }))
    const audio = await readFile(output)
    await sock.sendMessage(jid, voice
      ? { audio, mimetype: 'audio/ogg; codecs=opus', ptt: true }
      : { audio, mimetype: 'audio/mpeg', ptt: false, fileName: `${effect}.mp3` }, { quoted: message })
    return true
  } catch (error) {
    console.error('FX failed:', error.message)
    if (error.code === 'BUSY') await reply('Yuki is busy right now. Try again in a minute.')
    else if (OLD_MEDIA_RE.test(error.message)) await reply('I can’t open that old file anymore. Send it again and reply right away.')
    else await reply('That effect didn’t work on this file. Try another effect or a shorter clip.')
    return false
  } finally {
    await rm(folder, { recursive: true, force: true })
  }
}

function splitForTts(text, size = 180) {
  const chunks = []
  let rest = text.trim()
  while (rest.length > size) {
    let cut = rest.lastIndexOf(' ', size)
    if (cut < size / 2) cut = size
    chunks.push(rest.slice(0, cut).trim())
    rest = rest.slice(cut).trim()
  }
  if (rest) chunks.push(rest)
  return chunks
}

async function handleTts(sock, jid, message, args) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  let text = args.trim()
  let lang = 'en'
  const first = text.split(/\s+/)[0]?.toLowerCase()
  if (first && LANGS[first] && text.split(/\s+/).length > 1) { lang = LANGS[first]; text = text.slice(first.length).trim() }
  if (!text) { const ctx = contextOf(message.message); text = (ctx?.quotedMessage ? textOf(ctx.quotedMessage) : '').trim() }
  if (!text) { await reply('*TEXT TO VOICE*\n\n*-tts hello how are you*\n*-tts si ආයුබෝවන්*\n*-tts ta வணக்கம்*\n\nLanguages: en, si, ta, hi, ja, ko, es, fr, de, ar and more. You can also reply to a message with *-tts*.'); return false }
  const folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-tts-'))
  try {
    const parts = []
    for (const chunk of splitForTts(text.replace(/\s+/g, ' ').slice(0, 600))) {
      const response = await fetch(`https://translate.google.com/translate_tts?ie=UTF-8&client=tw-ob&tl=${lang}&q=${encodeURIComponent(chunk)}`, {
        headers: { 'user-agent': 'Mozilla/5.0 (compatible; YukiBot/1.0)' }, signal: AbortSignal.timeout(15_000)
      })
      if (!response.ok) throw new Error(`TTS returned HTTP ${response.status}`)
      parts.push(Buffer.from(await response.arrayBuffer()))
    }
    const input = path.join(folder, 'speech.mp3')
    const output = path.join(folder, 'speech.ogg')
    await writeFile(input, Buffer.concat(parts))
    await run(ffmpegPath || 'ffmpeg', ['-y', '-i', input, '-c:a', 'libopus', '-b:a', '32k', '-ac', '1', '-ar', '48000', output], { timeoutMs: 60_000 })
    await sock.sendMessage(jid, { audio: await readFile(output), mimetype: 'audio/ogg; codecs=opus', ptt: true }, { quoted: message })
    return true
  } catch (error) {
    console.error('TTS failed:', error.message)
    await reply('I couldn’t make that voice right now. Try again in a bit.')
    return false
  } finally {
    await rm(folder, { recursive: true, force: true })
  }
}

async function handleTranslate(sock, jid, message, args) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  const words = args.trim().split(/\s+/).filter(Boolean)
  let lang = 'en'
  if (words[0] && LANGS[words[0].toLowerCase()]) lang = LANGS[words.shift().toLowerCase()]
  let text = words.join(' ')
  if (!text) { const ctx = contextOf(message.message); text = (ctx?.quotedMessage ? textOf(ctx.quotedMessage) : '').trim() }
  if (!text) { await reply('*TRANSLATE*\n\nReply to a message with *-tr si* or type *-tr en ආයුබෝවන්*\nLanguages: en, si, ta, hi, ja, ko, es, fr, de, ar, ru, zh…'); return false }
  try {
    const response = await fetch(`https://translate.googleapis.com/translate_a/single?client=gtx&sl=auto&tl=${lang}&dt=t&q=${encodeURIComponent(text.slice(0, 1500))}`, { signal: AbortSignal.timeout(15_000) })
    if (!response.ok) throw new Error(`Translate returned HTTP ${response.status}`)
    const data = await response.json()
    const translated = (data?.[0] ?? []).map(part => part?.[0] ?? '').join('').trim()
    if (!translated) throw new Error('Empty translation')
    await reply(`*TRANSLATED*  ${data?.[2] ?? 'auto'} → ${lang}\n\n${translated}`)
    return true
  } catch (error) {
    console.error('Translate failed:', error.message)
    await reply('I couldn’t translate that right now. Try again in a bit.')
    return false
  }
}

async function handleScreenshot(sock, jid, message, args) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  let url = resolveLink(message, args) ?? (args.trim().match(/^[\w.-]+\.[a-z]{2,}(\/\S*)?$/i) ? `https://${args.trim()}` : null)
  if (!url) { await reply('*SCREENSHOT*\n\nUse *-ss google.com* or *-ss https://example.com*'); return false }
  try {
    const parsed = new URL(url)
    if (!/^https?:$/.test(parsed.protocol)) throw new Error('bad protocol')
    url = parsed.href
  } catch { await reply('That doesn’t look like a website link.'); return false }
  try {
    await reply('Taking a screenshot… 📸')
    const image = await downloadBuffer(`https://image.thum.io/get/width/1280/crop/800/noanimate/${url}`)
    await sock.sendMessage(jid, { image, caption: `*${new URL(url).hostname}*` }, { quoted: message })
    return true
  } catch (error) {
    console.error('Screenshot failed:', error.message)
    await reply('I couldn’t take a screenshot of that site. Try again in a bit.')
    return false
  }
}

async function handleWeather(sock, jid, message, args) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  const city = args.trim().slice(0, 60)
  if (!city) { await reply('*WEATHER*\n\nUse *-weather Colombo*'); return false }
  try {
    const response = await fetch(`https://wttr.in/${encodeURIComponent(city)}?format=j1`, { signal: AbortSignal.timeout(15_000), headers: { 'user-agent': 'curl/8.0' } })
    if (!response.ok) throw new Error(`HTTP ${response.status}`)
    const data = await response.json()
    const now = data.current_condition?.[0]
    const area = data.nearest_area?.[0]
    if (!now) throw new Error('No weather data')
    const place = [area?.areaName?.[0]?.value, area?.country?.[0]?.value].filter(Boolean).join(', ') || city
    await sendAdText(sock, jid, [
      `*${place}*`,
      '',
      `🌡️ ${now.temp_C}°C  (feels like ${now.FeelsLikeC}°C)`,
      `☁️ ${now.weatherDesc?.[0]?.value ?? '-'}`,
      `💧 Humidity ${now.humidity}%`,
      `💨 Wind ${now.windspeedKmph} km/h`,
      `🌧️ Rain ${now.precipMM} mm`
    ].join('\n'), { title: 'Weather', body: place, quoted: message })
    return true
  } catch (error) {
    console.error('Weather failed:', error.message)
    await reply(`I couldn’t find the weather for “${city}”. Check the spelling.`)
    return false
  }
}

async function handleExtra(sock, jid, message, name, args) {
  if (name === 'fx' || name === 'effect') return handleFx(sock, jid, message, args)
  if (name === 'tts') return handleTts(sock, jid, message, args)
  if (name === 'tr' || name === 'translate') return handleTranslate(sock, jid, message, args)
  if (name === 'ss' || name === 'screenshot') return handleScreenshot(sock, jid, message, args)
  if (name === 'weather') return handleWeather(sock, jid, message, args)
  return false
}

// ---- anti-delete: show messages people delete ---------------------------------
// Modes (owner only):  -antidelete on = resend in the same chat,  -antidelete owner = send only to the owner,  off
const antiStore = new Map()
function senderLabel(stored) {
  const name = String(stored.pushName ?? '').trim()
  const phoneJid = [stored.key?.participantAlt, stored.key?.remoteJidAlt, stored.key?.participant, stored.key?.remoteJid]
    .find(id => typeof id === 'string' && id.endsWith('@s.whatsapp.net'))
  const number = phoneJid ? `+${idUser(phoneJid)}` : ''
  return name ? (number ? `${name} (${number})` : name) : (number || 'Unknown member')
}
const botDeleted = new Set()
const revokeSeen = new Set()
const antiDeleteMode = () => settings.antidelete ?? 'chat'
const antiEditMode = () => settings.antiedit ?? 'chat'

function rememberForAntiDelete(message) {
  const id = message?.key?.id
  if (!id || !message.message || message.key?.fromMe) return
  const node = unwrap(message.message)
  if (node.protocolMessage || node.reactionMessage || node.senderKeyDistributionMessage) return
  antiStore.set(id, message)
  while (antiStore.size > 1500) antiStore.delete(antiStore.keys().next().value)
}

async function handleRevoke(sock, key) {
  const mode = antiDeleteMode()
  const id = key?.id
  if (mode === 'off' || !id || revokeSeen.has(id) || botDeleted.has(id)) return
  revokeSeen.add(id)
  while (revokeSeen.size > 1000) revokeSeen.delete(revokeSeen.values().next().value)
  const stored = antiStore.get(id)
  if (!stored) return
  antiStore.delete(id)
  const chat = stored.key.remoteJid
  const sender = stored.key.participant ?? chat
  if (botKeys(sock).includes(idUser(sender))) return
  const dest = mode === 'owner' ? `${OWNER_NUMBERS[0]}@s.whatsapp.net` : chat
  let where = null
  if (isGroup(chat)) { try { where = (await getGroupMeta(sock, chat)).subject } catch {} }
  const header = [
    '*Deleted message*',
    `*From*   ${senderLabel(stored)}`,
    where ? `*Group*   ${where}` : (mode === 'owner' ? `*Chat*   +${idUser(chat)}` : null)
  ].filter(Boolean).join('\n')
  const mentions = []
  const card = await adCard('Anti-Delete') // "Message via ad" box above the notice
  const send = content => sock.sendMessage(dest, content, { quoted: card })
  const node = unwrap(stored.message)
  try {
    const download = () => downloadMediaMessage(stored, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
    const caption = text => (text ? `${header}\n\n${text}` : header)
    if (node.imageMessage) {
      await send({ image: await download(), caption: caption(node.imageMessage.caption), mentions })
    } else if (node.videoMessage) {
      await send({ video: await download(), mimetype: 'video/mp4', gifPlayback: Boolean(node.videoMessage.gifPlayback), caption: caption(node.videoMessage.caption), mentions })
    } else if (node.audioMessage) {
      const audio = await download()
      await send({ text: header, mentions })
      await send({ audio, mimetype: node.audioMessage.mimetype || 'audio/ogg; codecs=opus', ptt: Boolean(node.audioMessage.ptt) })
    } else if (node.stickerMessage) {
      const sticker = await download()
      await send({ text: header, mentions })
      await send({ sticker, isAnimated: Boolean(node.stickerMessage.isAnimated) })
    } else if (node.documentMessage) {
      await send({ document: await download(), mimetype: node.documentMessage.mimetype || 'application/octet-stream', fileName: node.documentMessage.fileName || 'file', caption: caption(node.documentMessage.caption), mentions })
    } else {
      const text = textOf(stored).trim()
      if (text) await send({ text: `${header}\n\n${text}`, mentions })
    }
  } catch (error) {
    console.warn('Anti-delete resend failed:', error.message)
  }
}

async function handleEdit(sock, key, newMessage) {
  const mode = antiEditMode()
  const id = key?.id
  if (mode === 'off' || !id || !newMessage) return
  const stored = antiStore.get(id)
  if (!stored) return
  const before = textOf(stored).trim()
  const after = textOf({ message: newMessage }).trim()
  if (!after || before === after) return
  const mark = `${id}|${after}`
  if (revokeSeen.has(mark)) return
  revokeSeen.add(mark)
  antiStore.set(id, { ...stored, message: newMessage }) // a later delete shows the newest text
  const chat = stored.key.remoteJid
  const sender = stored.key.participant ?? chat
  if (botKeys(sock).includes(idUser(sender))) return
  const dest = mode === 'owner' ? `${OWNER_NUMBERS[0]}@s.whatsapp.net` : chat
  let where = null
  if (isGroup(chat)) { try { where = (await getGroupMeta(sock, chat)).subject } catch {} }
  const lines = [
    '*Edited message*',
    `*From*   ${senderLabel(stored)}`,
    where ? `*Group*   ${where}` : (mode === 'owner' ? `*Chat*   +${idUser(chat)}` : null),
    '',
    '*Before*',
    before || '(no text)',
    '',
    '*After*',
    after
  ].filter(line => line !== null)
  try { await sock.sendMessage(dest, { text: lines.join('\n') }, { quoted: await adCard('Anti-Edit') }) }
  catch (error) { console.warn('Anti-edit resend failed:', error.message) }
}

async function handleAntiDelete(sock, jid, message, args, kind = 'antidelete') {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  const isEdit = kind === 'antiedit'
  const title = isEdit ? 'ANTI-EDIT' : 'ANTI-DELETE'
  const noun = isEdit ? 'edited' : 'deleted'
  if (!isOwner(message, jid)) {
    await reply(`Only the bot owner can change ${title.toLowerCase()}.`)
    return false
  }
  const modes = { on: 'chat', chat: 'chat', here: 'chat', owner: 'owner', inbox: 'owner', dm: 'owner', off: 'off' }
  const value = modes[args.trim().toLowerCase()]
  const current = isEdit ? antiEditMode() : antiDeleteMode()
  if (!value) {
    const label = { off: 'off', chat: 'on (shown in the same chat)', owner: 'owner only (sent to your inbox)' }[current]
    await reply(`*${title}*\n\nNow: ${label}\n\n*-${kind} on*  show ${noun} messages in the chat\n*-${kind} owner*  send them only to you\n*-${kind} off*  turn off`)
    return true
  }
  settings[kind] = value
  saveSettings()
  await reply(`${isEdit ? 'Anti-edit' : 'Anti-delete'} is now *${value === 'off' ? 'off' : value === 'chat' ? 'on' : 'owner only'}* `)
  return true
}

// ---- -vv / -vv2: open a view-once photo, video or voice note (reply to it) -----
// -vv shows it in the chat, -vv2 sends it to your DM. true = only the bot owner can use them.
// Yuki saves every view-once the moment it arrives (WhatsApp deletes the file after it is opened).
const VV_OWNER_ONLY = true
const viewOnceCache = new Map()

function viewOnceKind(raw) {
  const node = unwrap(raw)
  const flagged = raw.viewOnceMessage || raw.viewOnceMessageV2 || raw.viewOnceMessageV2Extension
    || node.imageMessage?.viewOnce || node.videoMessage?.viewOnce || node.audioMessage?.viewOnce
  if (!flagged) return null
  const kind = node.imageMessage ? 'image' : node.videoMessage ? 'video' : node.audioMessage ? 'audio' : null
  return kind ? { kind, node } : null
}

async function cacheViewOnce(sock, message) {
  const id = message?.key?.id
  if (!id || !message.message || viewOnceCache.has(id)) return
  const found = viewOnceKind(message.message)
  if (!found) return
  try {
    const buffer = await downloadMediaMessage(message, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
    if (!buffer?.length || buffer.length > 40 * 1024 * 1024) return
    viewOnceCache.set(id, { kind: found.kind, buffer, caption: found.node.imageMessage?.caption || found.node.videoMessage?.caption || undefined })
    while (viewOnceCache.size > 25) viewOnceCache.delete(viewOnceCache.keys().next().value)
  } catch (error) {
    console.warn('Could not save a view-once message:', error.message)
  }
}

async function handleViewOnce(sock, jid, message, toDm) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  if (VV_OWNER_ONLY && !isOwner(message, jid)) { await reply('Only the bot owner can open view-once messages.'); return false }
  const ctx = contextOf(message.message)
  if (!ctx?.stanzaId) {
    await reply(toDm ? 'Reply to a *view-once* message.\nIt will be sent to your DM.' : 'Reply to a *view-once* message to reveal it.')
    return false
  }
  let item = viewOnceCache.get(ctx.stanzaId) ?? null
  if (!item) {
    // not saved when it arrived: try to open it from the reply itself
    const found = ctx.quotedMessage ? viewOnceKind(ctx.quotedMessage) : null
    if (!found) {
      await reply(ctx.quotedMessage && !viewOnceKind(ctx.quotedMessage) && !incomingStore.has(ctx.stanzaId)
        ? 'This is not a view-once message, or Yuki was offline when it arrived.'
        : 'Yuki was offline when that view-once arrived, so it can’t be opened.')
      return false
    }
    try {
      const buffer = await downloadMediaMessage(quotedSource(jid, ctx), 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
      item = { kind: found.kind, buffer, caption: found.node.imageMessage?.caption || found.node.videoMessage?.caption || undefined }
    } catch (error) {
      console.error('View-once failed:', error.message)
      await reply('I can’t open that one anymore. Yuki must be online when the view-once arrives.')
      return false
    }
  }
  let dest = jid
  if (toDm) {
    dest = [message.key?.participantAlt, message.key?.participant, isGroup(jid) ? null : jid, message.key?.fromMe ? `${idUser(sock.user?.id)}@s.whatsapp.net` : null]
      .filter(Boolean).map(id => String(id).replace(/:\d+@/, '@'))
      .find(id => !id.endsWith('@g.us') && !id.endsWith('@broadcast'))
    if (!dest) { await reply('Could not find your DM.'); return false }
  }
  try {
    const payload = item.kind === 'image' ? { image: item.buffer, caption: item.caption }
      : item.kind === 'video' ? { video: item.buffer, caption: item.caption, mimetype: 'video/mp4' }
        : { audio: item.buffer, ptt: true, mimetype: 'audio/ogg; codecs=opus' }
    await sock.sendMessage(dest, payload, dest === jid ? { quoted: message } : undefined)
    if (dest !== jid) await reply('Sent to your DM.')
    return true
  } catch (error) {
    console.error('View-once send failed:', error.message)
    await reply('Error sending that view-once message.')
    return false
  }
}

// ---- owner tools (owner only) ------------------------------------------------
const OWNER_COMMANDS = new Set(['mode', 'block', 'unblock', 'setbio', 'setpp', 'join', 'leave', 'groups', 'bc', 'broadcast', 'stats', 'status'])
const botStartedAt = Date.now()
const fmtUptime = ms => {
  const total = Math.floor(ms / 1000)
  const d = Math.floor(total / 86400)
  const h = Math.floor((total % 86400) / 3600)
  const m = Math.floor((total % 3600) / 60)
  return `${d ? `${d}d ` : ''}${h}h ${m}m`
}

async function handleOwnerTool(sock, jid, message, name, args) {
  const reply = (text, mentions) => sock.sendMessage(jid, mentions ? { text, mentions } : { text }, { quoted: message })
  if (!isOwner(message, jid)) { await reply('Only the bot owner can use that one.'); return false }
  try {
    switch (name) {
      case 'mode': {
        const value = args.trim().toLowerCase()
        if (value !== 'public' && value !== 'private') {
          await reply(`*BOT MODE*\n\nNow: *${settings.mode ?? 'public'}*\n\n*-mode public*  everyone can use Yuki\n*-mode private*  only you can use Yuki`)
          return true
        }
        settings.mode = value
        saveSettings()
        await reply(`Yuki is now *${value}* `)
        return true
      }
      case 'block':
      case 'unblock': {
        const target = resolveTargets(message, args)[0] ?? (isGroup(jid) ? null : jid)
        if (!target) { await reply(`Mention someone, reply to them, or type the number: *-${name} 94771234567*`); return false }
        if (OWNER_NUMBERS.includes(idUser(target))) { await reply('I can’t do that to the owner.'); return false }
        await sock.updateBlockStatus(target, name)
        await reply(`${name === 'block' ? 'Blocked' : 'Unblocked'} ${tagOf(target)}`, [target])
        return true
      }
      case 'setbio': {
        if (!args.trim()) { await reply('Use *-setbio your new bio*'); return false }
        await sock.updateProfileStatus(args.trim().slice(0, 139))
        await reply('Bio updated ')
        return true
      }
      case 'setpp': {
        const media = findMedia(message, jid)
        if (!media || media.kind !== 'image') { await reply('Send a photo with *-setpp* as the caption, or reply to a photo with *-setpp*.'); return false }
        const buffer = await downloadMediaMessage(media.source, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
        await sock.updateProfilePicture(`${idUser(sock.user?.id)}@s.whatsapp.net`, buffer)
        await reply('Profile picture updated ')
        return true
      }
      case 'join': {
        const code = args.match(/chat\.whatsapp\.com\/([A-Za-z0-9]{10,})/i)?.[1]
        if (!code) { await reply('Use *-join https://chat.whatsapp.com/xxxx*'); return false }
        await sock.groupAcceptInvite(code)
        await reply('Joined the group ')
        return true
      }
      case 'leave': {
        if (!isGroup(jid)) { await reply('Use *-leave* inside the group you want Yuki to leave.'); return false }
        await reply('Bye everyone ')
        await sock.groupLeave(jid)
        return true
      }
      case 'groups': {
        const groups = Object.values((await sock.groupFetchAllParticipating()) ?? {}).sort((a, b) => String(a.subject).localeCompare(String(b.subject)))
        if (!groups.length) { await reply('Yuki is not in any group.'); return true }
        await reply(`*GROUPS (${groups.length})*\n\n${groups.slice(0, 40).map((g, i) => `${i + 1}. ${g.subject} (${g.participants?.length ?? '?'})`).join('\n')}${groups.length > 40 ? `\n…and ${groups.length - 40} more` : ''}`)
        return true
      }
      case 'bc':
      case 'broadcast': {
        const ctx = contextOf(message.message)
        const text = (args || (ctx?.quotedMessage ? textOf(ctx.quotedMessage) : '')).trim().slice(0, 1000)
        if (!text) { await reply('Use *-bc your message* to send it to every group Yuki is in.'); return false }
        const groups = Object.keys((await sock.groupFetchAllParticipating()) ?? {})
        await reply(`Sending to ${groups.length} group${groups.length === 1 ? '' : 's'}… (this takes about ${Math.ceil(groups.length * 2.5)}s)`)
        let sent = 0
        for (const group of groups) {
          try { await sock.sendMessage(group, { text: `*Announcement*\n\n${text}` }); sent++ }
          catch (error) { console.warn('Broadcast failed for', group, error.message) }
          await sleep(2500) // slow on purpose so WhatsApp does not flag the account
        }
        await reply(`Broadcast done: ${sent}/${groups.length} groups `)
        return sent > 0
      }
      case 'status': {
        const mem = process.memoryUsage()
        const total = os.totalmem()
        const free = os.freemem()
        const cpus = os.cpus() ?? []
        const load = os.loadavg()
        const cpuSummary = cpus.length ? `${cpus.length} logical cores (${cpus[0].model})` : 'unavailable'
        await reply([
          '*SYSTEM STATUS (BOT HOST)*',
          `*Platform* ${os.platform()} ${os.arch()}`,
          `*CPU* ${cpuSummary}${load.length ? `\n*Load avg* ${load.map(v => v.toFixed(2)).join(' / ')}` : ''}`,
          `*RAM* ${((total - free) / 1048576).toFixed(0)} / ${(total / 1048576).toFixed(0)} MB used`,
          `*Bot RSS* ${(mem.rss / 1048576).toFixed(0)} MB`,
          `*Uptime* ${fmtUptime(os.uptime() * 1000)}`,
          '',
          'GPU temperature is not available through this portable check.'
        ].join('\n'))
        return true
      }
      case 'stats': {
        let groupCount = '?'
        try { groupCount = Object.keys((await sock.groupFetchAllParticipating()) ?? {}).length } catch {}
        const onOff = value => (value === 'off' ? 'off' : value === 'owner' ? 'owner only' : 'on')
        await sock.sendMessage(jid, { text: [
          '*YUKI  STATS*',
          '',
          `*Online for*   ${fmtUptime(Date.now() - botStartedAt)}`,
          `*Memory*   ${Math.round(process.memoryUsage().rss / 1048576)} MB`,
          `*Groups*   ${groupCount}`,
          `*Jobs*   ${activeJobs} running · ${jobWaiters.length} waiting`,
          `*Mode*   ${settings.mode ?? 'public'}`,
          '',
          `*Anti-delete*   ${onOff(antiDeleteMode())}`,
          `*Anti-edit*   ${onOff(antiEditMode())}`,
          `*Saved view-once*   ${viewOnceCache.size}`
        ].join('\n') }, { quoted: await adCard('Yuki Stats') })
        return true
      }
    }
  } catch (error) {
    console.error(`Owner tool ${name} failed:`, error.message)
    await reply(`That didn’t work: ${String(error.message).slice(0, 120)}`)
    return false
  }
  return false
}

// ---- "Message via ad" card used above notices (same trick as -ping and -owner) --------
async function adCard(label) {
  const thumb = await getCardThumb()
  const name = String(label).replace(/[\r\n;]/g, ' ').slice(0, 40)
  return {
    key: { remoteJid: 'status@broadcast', fromMe: false, id: `YUKI-AD-${Date.now()}-${Math.floor(Math.random() * 1e4)}`, participant: '0@s.whatsapp.net' },
    message: {
      contactMessage: {
        displayName: name,
        vcard: `BEGIN:VCARD\nVERSION:3.0\nN:;${name};;;\nFN:${name}\nTEL;type=CELL;waid=${OWNER_NUMBER}:+${OWNER_NUMBER}\nEND:VCARD`,
        ...(thumb ? { jpegThumbnail: thumb } : {})
      }
    }
  }
}

// ---- new commands: -info, -setinfo, -brat, -fancy, -lyrics, -poll, -remind, -pp, -tomp3 ----
const NEW_COMMANDS = new Set(['rank', 'level', 'top', 'leaderboard', 'graph', 'plot', 'see', 'hear', 'infomode', 'aistatus', 'imagine', 'art', 'summary', 'recap', 'meme', 'info', 'about', 'setinfo', 'brat', 'lyrics', 'lyric', 'poll', 'remind', 'pp', 'dp', 'tomp3', 'toaudio'])
const INFO_VIDEO_FILE = './yuki_info.mp4'
const shortLabel = (text, max) => (String(text).length > max ? `${String(text).slice(0, max - 1)}…` : String(text))
const xmlEscape = text => String(text).replace(/[<>&"']/g, ch => ({ '<': '&lt;', '>': '&gt;', '&': '&amp;', '"': '&quot;', "'": '&apos;' })[ch])
function bratLines(text) {
  for (let size = 190; size >= 36; size -= 6) {
    const perLine = Math.max(3, Math.floor(464 / (size * 0.52)))
    const lines = []
    let line = ''
    for (let word of text.split(' ')) {
      while (word.length > perLine) { // very long word: cut it
        if (line) { lines.push(line); line = '' }
        lines.push(word.slice(0, perLine))
        word = word.slice(perLine)
      }
      if (!line) line = word
      else if ((line + ' ' + word).length <= perLine) line += ' ' + word
      else { lines.push(line); line = word }
    }
    if (line) lines.push(line)
    if (lines.length * size * 1.06 <= 470) return { size, lines }
  }
  return { size: 36, lines: [text.slice(0, 200)] }
}
async function makeBratImage(text) {
  const clean = text.toLowerCase().replace(/\s+/g, ' ').trim().slice(0, 160)
  const { size, lines } = bratLines(clean)
  const rows = lines.map((line, i) => `<text x="26" y="${26 + size * 0.86 + i * size * 1.06}" font-size="${size}" font-family="Arial, Helvetica, sans-serif" fill="#000">${xmlEscape(line)}</text>`).join('')
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="512" height="512"><rect width="512" height="512" fill="#8ace00"/><filter id="b"><feGaussianBlur stdDeviation="1.7"/></filter><g filter="url(#b)">${rows}</g></svg>`
  const sharp = (await import('sharp')).default
  return sharp(Buffer.from(svg)).png().toBuffer()
}

// Finds the right song (title, artist, album, length) and gives links to read the lyrics on the lyric sites.
// Yuki does not paste full lyrics into chats: they are copyrighted, and the free lyric APIs were wrong or down most of the time.
async function fetchLyrics(query) {
  const response = await fetch(`https://lrclib.net/api/search?q=${encodeURIComponent(query)}`, {
    signal: AbortSignal.timeout(12_000), headers: { 'user-agent': 'YukiBot/2.0' }
  })
  if (!response.ok) throw new Error(`lrclib HTTP ${response.status}`)
  const hit = (await response.json())?.[0]
  if (!hit?.trackName) return null
  const name = `${hit.artistName ?? ''} ${hit.trackName}`.trim()
  return {
    title: hit.trackName, artist: hit.artistName ?? 'Unknown', album: hit.albumName ?? null, seconds: hit.duration ?? null,
    genius: `https://genius.com/search?q=${encodeURIComponent(name)}`,
    google: `https://www.google.com/search?q=${encodeURIComponent(`${name} lyrics`)}`
  }
}

// ---- group chat log for -summary (kept in memory only, newest 400 per group) ----
const groupLog = new Map()
let activityDirty = false
setInterval(() => { if (activityDirty) { activityDirty = false; saveSettings() } }, 45_000).unref?.()
const XP_K = 25 // level = floor(sqrt(xp / XP_K))
const levelOf = xp => Math.floor(Math.sqrt(xp / XP_K))
const xpForLevel = level => XP_K * level * level
// Rank tiers by level. Bronze is where everyone starts, Grandmaster is the top.
const TIERS = [
  { name: 'Bronze', min: 0, c1: '#e0a060', c2: '#7a4a1a', glow: '#cd7f32' },
  { name: 'Silver', min: 3, c1: '#eef1f6', c2: '#7d8696', glow: '#c0c6d0' },
  { name: 'Gold', min: 6, c1: '#ffe27a', c2: '#b8860b', glow: '#f4c430' },
  { name: 'Platinum', min: 10, c1: '#8ff5e6', c2: '#1f8f86', glow: '#2ee6d0' },
  { name: 'Diamond', min: 15, c1: '#a5d8ff', c2: '#2f6fd6', glow: '#5b9dff' },
  { name: 'Master', min: 21, c1: '#e2b0ff', c2: '#7a2fd0', glow: '#b05bff' },
  { name: 'Grandmaster', min: 28, c1: '#ff9a9a', c2: '#b3122b', glow: '#ff3b57' }
]
const tierIndexOf = level => { let k = 0; TIERS.forEach((t, i) => { if (level >= t.min) k = i }); return k }
const tierOf = level => TIERS[tierIndexOf(level)]
// Finds a person's counted activity by phone id or LID, whichever form the group used.
function findActivity(group, jid) {
  const user = idUser(jid)
  for (const [key, entry] of Object.entries(group)) if (idUser(key) === user || entry.a === user) return [key, entry]
  return [null, null]
}
function countActivity(jid, who, name, alt) {
  settings.activity ??= {}
  if (!settings.activity[jid] && Object.keys(settings.activity).length >= 300) return null
  const group = (settings.activity[jid] ??= {})
  const entry = (group[who] ??= { n: '', m: 0, x: 0, t: 0 })
  if (name) entry.n = String(name).slice(0, 30)
  if (alt && idUser(alt) !== idUser(who)) entry.a = idUser(alt) // the same person can show up as a phone id or a LID
  entry.m++
  const now = Date.now()
  let promoted = null
  if (now - entry.t > 60_000) {
    const before = tierIndexOf(levelOf(entry.x))
    entry.t = now
    entry.x += 5 + Math.floor(Math.random() * 8) // XP once a minute per person, so spam does not farm levels
    const after = tierIndexOf(levelOf(entry.x))
    if (after > before) promoted = { who, name: entry.n, level: levelOf(entry.x), tier: TIERS[after] }
  }
  activityDirty = true
  return promoted
}

function logGroupMessage(message, sock) {
  const jid = message.key?.remoteJid
  if (!isGroup(jid)) return
  const node = unwrap(message.message)
  if (node.protocolMessage || node.reactionMessage || node.senderKeyDistributionMessage) return
  const text = textOf(message).trim()
  if (/^[-.!]/.test(text)) return
  // messages sent from the linked phone itself (the owner) count too, under the linked account
  const who = message.key.fromMe ? `${idUser(sock?.user?.id)}@s.whatsapp.net` : (message.key.participant ?? jid)
  const promoted = countActivity(jid, who, message.key.fromMe ? (sock?.user?.name || 'Owner') : message.pushName, message.key.participantAlt)
  if (text) {
    let list = groupLog.get(jid)
    if (!list) {
      list = []
      groupLog.set(jid, list)
      while (groupLog.size > 100) groupLog.delete(groupLog.keys().next().value)
    }
    list.push({ name: String(message.pushName || idUser(who)).slice(0, 30), text: text.slice(0, 300) })
    if (list.length > 400) list.splice(0, list.length - 400)
  }
  return promoted
}

// ---- picture tools: -wasted, -jail, -pride, -meme ---------------------------------
async function pictureFor(sock, jid, message, args) {
  const ctx = contextOf(message.message)
  const own = unwrap(message.message)
  const quotedNode = ctx?.quotedMessage ? unwrap(ctx.quotedMessage) : null
  const hasPicture = node => node && (node.imageMessage || node.stickerMessage)
  const node = hasPicture(own) ? own : hasPicture(quotedNode) ? quotedNode : null
  if (node) {
    const source = node === own ? message : quotedSource(jid, ctx)
    return downloadMediaMessage(source, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
  }
  const target = resolveTargets(message, args)[0] ?? (message.key?.participant ?? jid)
  const url = await sock.profilePictureUrl(target, 'image') // throws when the person has no photo or hides it
  return downloadBuffer(url)
}

function wrapWords(text, perLine) {
  const lines = []
  let line = ''
  for (const word of text.split(/\s+/).filter(Boolean)) {
    if (!line) line = word
    else if ((line + ' ' + word).length <= perLine) line += ' ' + word
    else { lines.push(line); line = word }
  }
  if (line) lines.push(line)
  return lines.slice(0, 4)
}
async function makeMeme(input, topText, bottomText) {
  const sharp = (await import('sharp')).default
  const picture = sharp(input).rotate()
  const meta = await picture.metadata()
  const width = Math.min(720, meta.width ?? 720)
  const height = Math.round((meta.height ?? width) * (width / (meta.width ?? width)))
  const base = await picture.resize(width, height).png().toBuffer()
  const fontSize = Math.max(22, Math.round(width / 9))
  const perLine = Math.max(6, Math.floor(width / (fontSize * 0.58)))
  const draw = (lines, fromBottom) => lines.map((line, i) => {
    const y = fromBottom ? height - 22 - (lines.length - 1 - i) * fontSize * 1.05 : fontSize * 1.1 + i * fontSize * 1.05
    const safe = xmlEscape(line.toUpperCase())
    const attrs = `x="${width / 2}" y="${y}" text-anchor="middle" font-size="${fontSize}" font-weight="bold" font-family="Impact, 'Arial Black', Arial, sans-serif"`
    return `<text ${attrs} fill="none" stroke="#000" stroke-width="${Math.max(4, fontSize / 6)}" stroke-linejoin="round">${safe}</text><text ${attrs} fill="#fff">${safe}</text>`
  }).join('')
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}">${draw(wrapWords(topText, perLine), false)}${draw(wrapWords(bottomText, perLine), true)}</svg>`
  return sharp(base).composite([{ input: Buffer.from(svg) }]).jpeg({ quality: 90 }).toBuffer()
}

async function generateImage(prompt) {
  let lastError
  for (let attempt = 0; attempt < 2; attempt++) {
    try {
      const url = `https://image.pollinations.ai/prompt/${encodeURIComponent(prompt.slice(0, 400))}?width=1024&height=1024&nologo=true&enhance=true&seed=${Math.floor(Math.random() * 1_000_000)}`
      const response = await fetch(url, { signal: AbortSignal.timeout(90_000) })
      if (!response.ok) throw new Error(`HTTP ${response.status}`)
      if (!/^image\//i.test(response.headers.get('content-type') ?? '')) throw new Error('not an image')
      const buffer = Buffer.from(await response.arrayBuffer())
      if (buffer.length < 2000) throw new Error('empty image')
      return buffer
    } catch (error) { lastError = error }
  }
  throw lastError
}

// ---- rank cards: -rank, -top (tier badges Bronze to Grandmaster) ---------------------
const FONT = "Inter, 'Segoe UI', Arial, sans-serif"
async function roundAvatar(buffer, size) {
  const sharp = (await import('sharp')).default
  const mask = Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" width="${size}" height="${size}"><circle cx="${size / 2}" cy="${size / 2}" r="${size / 2}" fill="#fff"/></svg>`)
  return sharp(buffer).resize(size, size, { fit: 'cover' }).composite([{ input: mask, blend: 'dest-in' }]).png().toBuffer()
}
async function fetchAvatar(sock, jid) {
  try { return await downloadBuffer(await sock.profilePictureUrl(jid, 'image'), 3 * 1024 * 1024) } catch { return null }
}

// One tier badge drawn as SVG (shield + star + one pip per tier; Master and Grandmaster get wings, Grandmaster a crown).
// Drawn on a 100 x 130 grid, placed with (x, y) and scaled by `scale`.
function tierBadge(tier, x, y, scale = 1) {
  const i = TIERS.indexOf(tier)
  const id = `tb${i}_${Math.round(x)}_${Math.round(y)}`
  const star = (cx, cy, r1, r2) => Array.from({ length: 10 }, (_, k) => {
    const a = (Math.PI / 5) * k - Math.PI / 2
    const r = k % 2 ? r2 : r1
    return `${(cx + r * Math.cos(a)).toFixed(1)},${(cy + r * Math.sin(a)).toFixed(1)}`
  }).join(' ')
  const pips = Array.from({ length: i + 1 }, (_, k) => {
    const total = i + 1
    return `<circle cx="${(50 + (k - (total - 1) / 2) * 11).toFixed(1)}" cy="100" r="3.6" fill="#fff" fill-opacity="0.95"/>`
  }).join('')
  const wings = i >= 5 ? `<path d="M10 40 L-14 28 L-6 50 L-16 62 L8 62 Z" fill="${tier.c2}" stroke="${tier.c1}" stroke-width="2"/><path d="M90 40 L114 28 L106 50 L116 62 L92 62 Z" fill="${tier.c2}" stroke="${tier.c1}" stroke-width="2"/>` : ''
  const crown = i === 6 ? `<path d="M26 12 L36 -6 L44 8 L50 -10 L56 8 L64 -6 L74 12 Z" fill="${tier.c1}" stroke="${tier.c2}" stroke-width="2.5" stroke-linejoin="round"/>` : ''
  return `<g transform="translate(${x} ${y}) scale(${scale})">
<defs><linearGradient id="${id}" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="${tier.c1}"/><stop offset="1" stop-color="${tier.c2}"/></linearGradient></defs>
${wings}
<path d="M50 4 L92 18 V62 C92 90 70 108 50 120 C30 108 8 90 8 62 V18 Z" fill="${tier.glow}" fill-opacity="0.28" transform="translate(0 2) scale(1.0)"/>
<path d="M50 4 L92 18 V62 C92 90 70 108 50 120 C30 108 8 90 8 62 V18 Z" fill="url(#${id})" stroke="#fff" stroke-opacity="0.85" stroke-width="3" stroke-linejoin="round"/>
<path d="M50 14 L82 25 V61 C82 83 65 97 50 107 C35 97 18 83 18 61 V25 Z" fill="#000" fill-opacity="0.22"/>
<polygon points="${star(50, 54, 25, 11)}" fill="#fff" fill-opacity="0.96" stroke="${tier.c2}" stroke-width="2" stroke-linejoin="round"/>
${pips}${crown}</g>`
}

async function makeRankCard({ name, rank, total, level, xp, messages, avatar }) {
  const sharp = (await import('sharp')).default
  const tier = tierOf(level)
  const nextTier = TIERS[tierIndexOf(level) + 1]
  const base = xpForLevel(level)
  const next = xpForLevel(level + 1)
  const progress = Math.max(0.02, Math.min(1, (xp - base) / (next - base)))
  const initial = xmlEscape((name || '?').trim().charAt(0).toUpperCase() || '?')
  const toTier = nextTier ? `${nextTier.name} at level ${nextTier.min}` : 'Top tier reached'
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="340">
<defs><linearGradient id="bg" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#1d2130"/><stop offset="1" stop-color="#0f111a"/></linearGradient>
<linearGradient id="bar" x1="0" y1="0" x2="1" y2="0"><stop offset="0" stop-color="${tier.c1}"/><stop offset="1" stop-color="${tier.c2}"/></linearGradient>
<radialGradient id="aura" cx="0.88" cy="0.5" r="0.45"><stop offset="0" stop-color="${tier.glow}" stop-opacity="0.35"/><stop offset="1" stop-color="${tier.glow}" stop-opacity="0"/></radialGradient></defs>
<rect width="1000" height="340" rx="30" fill="url(#bg)"/><rect width="1000" height="340" rx="30" fill="url(#aura)"/>
<circle cx="150" cy="170" r="104" fill="none" stroke="${tier.glow}" stroke-width="6"/>
<circle cx="150" cy="170" r="96" fill="#2c3140"/><text x="150" y="194" text-anchor="middle" font-size="70" font-weight="bold" font-family="${FONT}" fill="#8892a6">${initial}</text>
<text x="292" y="104" font-size="44" font-weight="bold" font-family="${FONT}" fill="#fff">${xmlEscape(shortLabel(name || 'Member', 20))}</text>
<text x="292" y="146" font-size="28" font-weight="bold" font-family="${FONT}" fill="${tier.c1}">${tier.name.toUpperCase()}  -  Level ${level}</text>
<text x="292" y="182" font-size="22" font-family="${FONT}" fill="#aab3c5">Rank #${rank} of ${total}</text>
<rect x="292" y="206" width="540" height="30" rx="15" fill="#2c3140"/>
<rect x="292" y="206" width="${(540 * progress).toFixed(0)}" height="30" rx="15" fill="url(#bar)"/>
<text x="292" y="274" font-size="22" font-family="${FONT}" fill="#aab3c5">${xp} / ${next} XP</text>
<text x="832" y="274" text-anchor="end" font-size="22" font-family="${FONT}" fill="#aab3c5">${messages} messages</text>
<text x="292" y="308" font-size="20" font-family="${FONT}" fill="#7d879b">${xmlEscape(toTier)}</text>
${tierBadge(tier, 852, 70, 1.15)}</svg>`
  let image = sharp(Buffer.from(svg)).png()
  if (avatar) {
    const circle = await roundAvatar(avatar, 192)
    image = sharp(await image.toBuffer()).composite([{ input: circle, left: 54, top: 74 }]).png()
  }
  return image.toBuffer()
}

async function makeTopCard(title, rows) {
  const sharp = (await import('sharp')).default
  const most = Math.max(1, ...rows.map(row => row.x))
  const rowH = 92
  const height = 150 + rows.length * rowH + 20
  const medal = ['#f4c430', '#c0c6d0', '#cd7f32']
  const body = rows.map((row, i) => {
    const y = 130 + i * rowH
    const tier = tierOf(row.level)
    const width = Math.max(16, Math.round((row.x / most) * 470))
    const color = medal[i] ?? '#5b8def'
    return `<circle cx="62" cy="${y + 34}" r="26" fill="${color}"/><text x="62" y="${y + 44}" text-anchor="middle" font-size="28" font-weight="bold" font-family="${FONT}" fill="#14161c">${i + 1}</text>
<text x="112" y="${y + 26}" font-size="26" font-weight="bold" font-family="${FONT}" fill="#fff">${xmlEscape(shortLabel(row.n || 'Member', 20))}</text>
<text x="112" y="${y + 52}" font-size="18" font-weight="bold" font-family="${FONT}" fill="${tier.c1}">${tier.name.toUpperCase()}  Lv ${row.level}  -  ${row.m} msgs</text>
<rect x="112" y="${y + 62}" width="${width}" height="12" rx="6" fill="${tier.glow}"/>
${tierBadge(tier, 790, y - 6, 0.62)}`
  }).join('')
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="900" height="${height}"><rect width="900" height="${height}" rx="28" fill="#14161c"/>
<text x="40" y="66" font-size="40" font-weight="bold" font-family="${FONT}" fill="#fff">Top chatters</text>
<text x="40" y="98" font-size="22" font-family="${FONT}" fill="#8892a6">${xmlEscape(shortLabel(title, 40))}</text>${body}</svg>`
  return sharp(Buffer.from(svg)).png().toBuffer()
}

// Sent automatically in the group when someone reaches a new tier.
async function makePromoCard(name, level, tier) {
  const sharp = (await import('sharp')).default
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="800" height="360">
<defs><radialGradient id="g" cx="0.5" cy="0.45" r="0.6"><stop offset="0" stop-color="${tier.glow}" stop-opacity="0.45"/><stop offset="1" stop-color="#0f111a" stop-opacity="1"/></radialGradient></defs>
<rect width="800" height="360" rx="28" fill="#0f111a"/><rect width="800" height="360" rx="28" fill="url(#g)"/>
<text x="400" y="54" text-anchor="middle" font-size="26" font-weight="bold" letter-spacing="6" font-family="${FONT}" fill="${tier.c1}">RANK UP</text>
${tierBadge(tier, 330, 74, 1.4)}
<text x="400" y="300" text-anchor="middle" font-size="38" font-weight="bold" font-family="${FONT}" fill="#fff">${xmlEscape(shortLabel(name || 'Member', 22))}</text>
<text x="400" y="336" text-anchor="middle" font-size="24" font-family="${FONT}" fill="${tier.c1}">is now ${tier.name} - level ${level}</text></svg>`
  return sharp(Buffer.from(svg)).png().toBuffer()
}

// ---- graph plotter: -graph ------------------------------------------------------------
const MATH_FUNCS = {
  sin: Math.sin, cos: Math.cos, tan: Math.tan, asin: Math.asin, acos: Math.acos, atan: Math.atan, sqrt: Math.sqrt, abs: Math.abs,
  ln: Math.log, log: Math.log10, log2: Math.log2, exp: Math.exp, floor: Math.floor, ceil: Math.ceil, round: Math.round, sinh: Math.sinh, cosh: Math.cosh, tanh: Math.tanh
}
function compileMath(source) {
  const names = [...Object.keys(MATH_FUNCS), 'pi', 'e', 'x'].sort((a, b) => b.length - a.length)
  const src = String(source).toLowerCase().replace(/\s+/g, '').replace(/π/g, 'pi').replace(/\*\*/g, '^')
  if (!src || src.length > 80) throw new Error('bad expression')
  const tokens = []
  for (let i = 0; i < src.length;) {
    const rest = src.slice(i)
    const num = rest.match(/^(\d+\.?\d*|\.\d+)/)
    if (num) { tokens.push({ t: 'n', v: parseFloat(num[1]) }); i += num[1].length; continue }
    if (/^[-+*/^(),]/.test(rest)) { tokens.push({ t: 'o', v: rest[0] }); i++; continue }
    const name = names.find(candidate => rest.startsWith(candidate))
    if (!name) throw new Error('unknown symbol')
    tokens.push({ t: 'i', v: name }); i += name.length
  }
  let pos = 0
  const isOp = v => tokens[pos]?.t === 'o' && tokens[pos].v === v
  const startsPrimary = () => tokens[pos] && (tokens[pos].t === 'n' || tokens[pos].t === 'i' || isOp('('))
  function add() {
    let left = mul()
    while (isOp('+') || isOp('-')) {
      const op = tokens[pos++].v
      const l = left
      const r = mul()
      left = op === '+' ? x => l(x) + r(x) : x => l(x) - r(x)
    }
    return left
  }
  function mul() {
    let left = unary()
    while (isOp('*') || isOp('/') || startsPrimary()) {
      const explicit = isOp('*') || isOp('/') ? tokens[pos++].v : '*'
      const l = left
      const r = unary()
      left = explicit === '*' ? x => l(x) * r(x) : x => l(x) / r(x)
    }
    return left
  }
  function unary() {
    if (isOp('-')) { pos++; const v = unary(); return x => -v(x) }
    if (isOp('+')) { pos++; return unary() }
    return power()
  }
  function power() {
    const base = primary()
    if (isOp('^')) { pos++; const exponent = unary(); return x => Math.pow(base(x), exponent(x)) }
    return base
  }
  function primary() {
    const token = tokens[pos++]
    if (!token) throw new Error('unexpected end')
    if (token.t === 'n') return () => token.v
    if (token.t === 'o' && token.v === '(') {
      const inner = add()
      if (!isOp(')')) throw new Error('missing )')
      pos++
      return inner
    }
    if (token.t === 'i') {
      if (token.v === 'x') return x => x
      if (token.v === 'pi') return () => Math.PI
      if (token.v === 'e') return () => Math.E
      const fn = MATH_FUNCS[token.v]
      if (!isOp('(')) throw new Error('function needs ( )')
      pos++
      const arg = add()
      if (!isOp(')')) throw new Error('missing )')
      pos++
      return x => fn(arg(x))
    }
    throw new Error('unexpected symbol')
  }
  const fn = add()
  if (pos !== tokens.length) throw new Error('unexpected symbol')
  return fn
}
function niceStep(range) {
  const rough = range / 7
  const pow = Math.pow(10, Math.floor(Math.log10(rough)))
  const unit = rough / pow
  return (unit < 1.5 ? 1 : unit < 3.5 ? 2 : unit < 7.5 ? 5 : 10) * pow
}
async function makeGraph(sources, xMin, xMax) {
  const sharp = (await import('sharp')).default
  const W = 900
  const H = 620
  const L = 74
  const T = 70
  const R = 30
  const B = 50
  const pw = W - L - R
  const ph = H - T - B
  const curves = sources.map(source => {
    const fn = compileMath(source)
    const points = []
    for (let i = 0; i <= 700; i++) {
      const x = xMin + ((xMax - xMin) * i) / 700
      let y
      try { y = fn(x) } catch { y = NaN }
      points.push([x, Number.isFinite(y) ? y : NaN])
    }
    return { source, points }
  })
  const values = curves.flatMap(curve => curve.points.map(point => point[1])).filter(Number.isFinite).sort((a, b) => a - b)
  if (!values.length) throw new Error('nothing to draw')
  let lo = values[0]
  let hi = values[values.length - 1]
  if (hi - lo > 1e4 || hi > 1e6 || lo < -1e6) { lo = values[Math.floor(values.length * 0.03)]; hi = values[Math.floor(values.length * 0.97)] }
  if (hi - lo < 1e-9) { lo -= 1; hi += 1 }
  const pad = (hi - lo) * 0.08
  const yMin = lo - pad
  const yMax = hi + pad
  const px = x => L + ((x - xMin) / (xMax - xMin)) * pw
  const py = y => T + (1 - (y - yMin) / (yMax - yMin)) * ph
  let grid = ''
  const xs = niceStep(xMax - xMin)
  for (let x = Math.ceil(xMin / xs) * xs; x <= xMax + 1e-9; x += xs) {
    grid += `<line x1="${px(x).toFixed(1)}" y1="${T}" x2="${px(x).toFixed(1)}" y2="${T + ph}" stroke="#2a2f3a"/><text x="${px(x).toFixed(1)}" y="${T + ph + 24}" text-anchor="middle" font-size="15" font-family="${FONT}" fill="#8892a6">${+x.toFixed(6)}</text>`
  }
  const ys = niceStep(yMax - yMin)
  for (let y = Math.ceil(yMin / ys) * ys; y <= yMax + 1e-9; y += ys) {
    grid += `<line x1="${L}" y1="${py(y).toFixed(1)}" x2="${L + pw}" y2="${py(y).toFixed(1)}" stroke="#2a2f3a"/><text x="${L - 10}" y="${(py(y) + 5).toFixed(1)}" text-anchor="end" font-size="15" font-family="${FONT}" fill="#8892a6">${+y.toFixed(6)}</text>`
  }
  let axes = ''
  if (xMin < 0 && xMax > 0) axes += `<line x1="${px(0).toFixed(1)}" y1="${T}" x2="${px(0).toFixed(1)}" y2="${T + ph}" stroke="#aab3c5" stroke-width="2"/>`
  if (yMin < 0 && yMax > 0) axes += `<line x1="${L}" y1="${py(0).toFixed(1)}" x2="${L + pw}" y2="${py(0).toFixed(1)}" stroke="#aab3c5" stroke-width="2"/>`
  const colors = ['#5b8def', '#ef476f', '#06d6a0']
  const jump = (yMax - yMin) * 1.5
  const paths = curves.map((curve, k) => {
    let d = ''
    let pen = false
    let prev = NaN
    for (const [x, y] of curve.points) {
      if (!Number.isFinite(y) || y < yMin - jump || y > yMax + jump || (Number.isFinite(prev) && Math.abs(y - prev) > jump)) { pen = false; prev = y; continue }
      d += `${pen ? 'L' : 'M'}${px(x).toFixed(1)} ${py(y).toFixed(1)} `
      pen = true
      prev = y
    }
    return `<path d="${d}" fill="none" stroke="${colors[k % 3]}" stroke-width="3.5" stroke-linejoin="round" clip-path="url(#plot)"/>`
  }).join('')
  const legend = curves.map((curve, k) => `<text x="${L + k * 250}" y="40" font-size="22" font-weight="bold" font-family="${FONT}" fill="${colors[k % 3]}">y = ${xmlEscape(shortLabel(curve.source.trim(), 22))}</text>`).join('')
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${W}" height="${H}"><defs><clipPath id="plot"><rect x="${L}" y="${T}" width="${pw}" height="${ph}"/></clipPath></defs>
<rect width="${W}" height="${H}" rx="24" fill="#14161c"/>${legend}${grid}${axes}${paths}<rect x="${L}" y="${T}" width="${pw}" height="${ph}" fill="none" stroke="#3a4152"/></svg>`
  return sharp(Buffer.from(svg)).png().toBuffer()
}

async function handleNew(sock, jid, message, name, args) {
  const reply = (text, mentions) => sock.sendMessage(jid, mentions ? { text, mentions } : { text }, { quoted: message })
  const sender = message.key?.participant ?? jid
  switch (name) {
    case 'info':
    case 'about': {
      const caption = [
        '*YUKI*',
        '',
        'Yuki is an all-in-one assistant for chats and groups. It makes stickers, downloads songs and videos, recognises music and anime, plays games with your friends, and keeps groups in order.',
        '',
        '*What it can do*',
        'Media    stickers, song and video downloads, voice and video effects, clips',
        'Create   AI images, brat stickers, memes, QR codes',
        'Search   YouTube, pictures, anime from a screenshot, song recognition, Wikipedia',
        'Groups   ranks from Bronze to Grandmaster, giveaways, admin tools, anti-link, anti-spam',
        'Extras   AI chat, translation, polls, reminders, chat summaries, view-once opener',
        '',
        '*Details*',
        `Owner    ${OWNER_NAME}`,
        'Made by  Kitty',
        `Online   ${fmtUptime(Date.now() - botStartedAt)}`,
        'Prefix   -   .   !',
        '',
        'Send *-help* for the full command list.'
      ].join('\n')
      const card = await adCard('Yuki Info')
      let video = null
      try { video = await readFile(INFO_VIDEO_FILE) } catch { /* no video set yet */ }
      if (video) {
        try {
          await sock.sendMessage(jid, { video, mimetype: 'video/mp4', caption, ...((settings.infomode ?? 'sound') === 'loop' ? { gifPlayback: true } : {}) }, { quoted: card }) // 'sound' = normal video with sound, 'loop' = auto-playing silent loop
          return true
        } catch (error) { console.warn('Info video failed, sending text:', error.message) }
      }
      const picked = await chooseHelpImage().catch(() => null)
      if (picked) { markHelpImageUsed(picked.id); reservedHelpImageIds.delete(picked.id) }
      if (picked?.image) await sock.sendMessage(jid, { image: picked.image, caption }, { quoted: card }).catch(() => sock.sendMessage(jid, { text: caption }, { quoted: card }))
      else await sock.sendMessage(jid, { text: caption }, { quoted: card })
      return true
    }
    case 'setinfo': {
      if (!isOwner(message, jid)) { await reply('Only the bot owner can change the info video.'); return false }
      if (/^(remove|off|reset)$/i.test(args.trim())) {
        await rm(INFO_VIDEO_FILE, { force: true })
        await reply('Info video removed. *-info* will show a picture again.')
        return true
      }
      const media = findMedia(message, jid)
      if (!media || media.kind !== 'video') { await reply('Send a video with *-setinfo* as the caption, or reply to a video with *-setinfo*.\n*-setinfo remove* goes back to the picture.'); return false }
      const buffer = await downloadMediaMessage(media.source, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
      if (!buffer?.length) { await reply('That video was empty.'); return false }
      const folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-info-'))
      try {
        const ffmpeg = ffmpegPath || 'ffmpeg'
        const raw = path.join(folder, 'in.bin')
        const out = path.join(folder, 'info.mp4')
        await writeFile(raw, buffer)
        let hasAudio = true
        try { await run(ffmpeg, ['-i', raw]) } catch (probe) { hasAudio = /Stream #\d+:\d+[^\n]*Audio:/.test(probe.message) }
        // re-encode to H.264 + AAC so the sound always plays in WhatsApp
        await limited(() => run(ffmpeg, ['-y', '-i', raw, '-t', '30', '-vf', "scale='min(480,iw)':-2,format=yuv420p", '-c:v', 'libx264', '-preset', 'veryfast', '-crf', '30', '-c:a', 'aac', '-b:a', '96k', '-movflags', '+faststart', out], { timeoutMs: 120_000 }))
        const result = await readFile(out)
        if (result.length > 16 * 1024 * 1024) { await reply('That video is still over 16 MB after compressing. Send a shorter one.'); return false }
        await writeFile(INFO_VIDEO_FILE, result)
        await reply(hasAudio ? 'Info video saved with sound. Try *-info*.' : 'Saved, but that video has no sound track. Videos saved as GIFs on WhatsApp have none, so send the original video to get sound.')
        return true
      } finally {
        await rm(folder, { recursive: true, force: true })
      }
    }
    case 'brat': {
      const ctx = contextOf(message.message)
      const text = (args || (ctx?.quotedMessage ? textOf({ message: ctx.quotedMessage }) : '')).trim()
      if (!text) { await reply('Use *-brat your text* and I’ll make the green brat sticker.'); return false }
      const png = await limited(() => makeBratImage(text))
      await sock.sendMessage(jid, { sticker: await makeStaticSticker(png) }, { quoted: message })
      return true
    }
    case 'lyrics':
    case 'lyric': {
      if (!args.trim()) { await reply('Use *-lyrics song name* or *-lyrics artist - song*.'); return false }
      const found = await fetchLyrics(args.trim().slice(0, 100)).catch(error => { console.warn('Lyrics lookup failed:', error.message); return null })
      if (!found) { await reply('I couldn’t find that song. Try *-lyrics artist - song name*.'); return false }
      const length = fmtDuration(found.seconds)
      await sock.sendMessage(jid, { text: [
        `*${found.title}*`, `${found.artist}${found.album ? `  •  ${found.album}` : ''}${length ? `  •  ${length}` : ''}`, '',
        '*Read the lyrics*', found.genius, found.google, '', `_Send *-d ${found.artist} ${found.title}* to download it._`
      ].join('\n') }, { quoted: await adCard('Lyrics') })
      return true
    }
    case 'rank':
    case 'level': {
      if (!isGroup(jid)) { await reply('Ranks work inside groups.'); return false }
      const group = settings.activity?.[jid] ?? {}
      const target = resolveTargets(message, args)[0] ?? senderJidOf(sock, message, jid)
      let [key, entry] = findActivity(group, target)
      if (!entry) {
        // nothing counted yet: show a fresh Bronze card instead of an error
        const mine = !resolveTargets(message, args).length
        entry = { n: mine ? (message.pushName || 'You') : idUser(target), m: 0, x: 0 }
        key = null
      }
      const ranked = Object.entries(group).sort((a, b) => b[1].x - a[1].x)
      const place = key ? ranked.findIndex(([id]) => id === key) + 1 : ranked.length + 1
      const card = await limited(async () => makeRankCard({ name: entry.n, rank: place, total: Math.max(ranked.length + (key ? 0 : 1), 1), level: levelOf(entry.x), xp: entry.x, messages: entry.m, avatar: await fetchAvatar(sock, target) }))
      await sock.sendMessage(jid, { image: card }, { quoted: message })
      return true
    }
    case 'top':
    case 'leaderboard': {
      if (!isGroup(jid)) { await reply('The leaderboard works inside groups.'); return false }
      const group = settings.activity?.[jid] ?? {}
      const rows = Object.values(group).sort((a, b) => b.x - a.x).slice(0, 8).map(entry => ({ n: entry.n, m: entry.m, x: entry.x, level: levelOf(entry.x) }))
      if (rows.length < 2) { await reply('Not enough activity yet. Yuki counts messages from the moment this feature was installed.'); return false }
      let title = 'This group'
      try { title = (await getGroupMeta(sock, jid)).subject || title } catch {}
      await sock.sendMessage(jid, { image: await limited(() => makeTopCard(title, rows)) }, { quoted: message })
      return true
    }
    case 'graph':
    case 'plot': {
      let expression = args.trim()
      let xMin = -10
      let xMax = 10
      const range = expression.match(/\s+in\s+(-?\d+(?:\.\d+)?)\s*(?:\.\.|to|,)\s*(-?\d+(?:\.\d+)?)\s*$/i)
      if (range) { xMin = Number(range[1]); xMax = Number(range[2]); expression = expression.slice(0, range.index) }
      if (!(xMax > xMin) || xMax - xMin > 1e6) { await reply('The range must go from a smaller number to a bigger one.'); return false }
      const sources = expression.split(/[;,]\s*(?=[^()]*(?:\(|$))/).map(part => part.replace(/^y\s*=\s*/i, '').trim()).filter(Boolean).slice(0, 3)
      if (!sources.length) { await reply('Draw any function:\n*-graph x^2 - 4*\n*-graph sin(x); cos(x)*\n*-graph 1/x in -5..5*\nYou can use sin, cos, tan, sqrt, abs, ln, log, exp, pi and e.'); return false }
      try {
        const picture = await limited(() => makeGraph(sources, xMin, xMax))
        await sock.sendMessage(jid, { image: picture }, { quoted: message })
        return true
      } catch (error) {
        await reply(`I couldn’t read that formula (${String(error.message).slice(0, 40)}). Example: *-graph x^2 - 4* or *-graph sin(x)*. Write multiplication as 2*x or 2x, and functions like sin(x).`)
        return false
      }
    }
    case 'see': {
      const own = unwrap(message.message)
      const ctx = contextOf(message.message)
      const quotedNode = ctx?.quotedMessage ? unwrap(ctx.quotedMessage) : null
      const has = node => node && (node.imageMessage || node.stickerMessage)
      const node = has(own) ? own : has(quotedNode) ? quotedNode : null
      if (!node) { await reply('Reply to a picture with *-see* and I’ll describe it, read the text in it, or solve it.\nAsk something specific: *-see what does this say in English?*'); return false }
      try {
        const source = node === own ? message : quotedSource(jid, ctx)
        const buffer = await downloadMediaMessage(source, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
        const sharp = (await import('sharp')).default
        const jpeg = await sharp(buffer).rotate().resize({ width: 1600, height: 1600, fit: 'inside', withoutEnlargement: true }).jpeg({ quality: 85 }).toBuffer()
        const answer = await limited(() => askVision(args.trim() || 'Describe this image. If it contains text, read it out exactly. If it shows a question or problem, solve it. Be concise and plain, no emojis.', jpeg))
        if (!answer) throw new Error('empty answer')
        await reply(answer.slice(0, 3000))
        return true
      } catch (error) {
        console.error('See failed:', error.message)
        if (error.code === 'NO_KEY') await reply('This needs a free AI key (Gemini or Groq). The owner can add it to *yuki_keys.json* (see *-aistatus*).')
        else if (OLD_MEDIA_RE.test(error.message)) await reply('I can’t open that old picture anymore. Send it again and reply right away.')
        else await reply('I couldn’t read that picture right now. Try again in a bit.')
        return false
      }
    }
    case 'hear': {
      const own = unwrap(message.message)
      const ctx = contextOf(message.message)
      const quotedNode = ctx?.quotedMessage ? unwrap(ctx.quotedMessage) : null
      const node = own.audioMessage ? own : quotedNode?.audioMessage ? quotedNode : null
      if (!node) { await reply('Reply to a voice note with *-hear* and I’ll write down what was said.'); return false }
      try {
        const source = node === own ? message : quotedSource(jid, ctx)
        const buffer = await downloadMediaMessage(source, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
        if (buffer.length > 24 * 1024 * 1024) { await reply('That audio is too long for me to transcribe.'); return false }
        const text = await limited(() => transcribeAudio(buffer, 'voice.ogg', 'audio/ogg'))
        await reply(text ? `*Transcript*\n\n${text.slice(0, 3500)}` : 'I couldn’t hear any words in that.')
        return Boolean(text)
      } catch (error) {
        console.error('Hear failed:', error.message)
        if (error.code === 'NO_KEY') await reply('This needs a free Groq key. The owner can add it to *yuki_keys.json* (see *-aistatus*).')
        else if (OLD_MEDIA_RE.test(error.message)) await reply('I can’t open that old audio anymore. Send it again and reply right away.')
        else await reply('I couldn’t transcribe that right now. Try again in a bit.')
        return false
      }
    }
    case 'infomode': {
      if (!isOwner(message, jid)) { await reply('Only the bot owner can change that.'); return false }
      const mode = args.trim().toLowerCase()
      if (mode !== 'loop' && mode !== 'sound') { await reply(`*INFO VIDEO MODE*\n\nNow: *${settings.infomode ?? 'sound'}*\n\n*-infomode sound*  normal video with sound (people tap play)\n*-infomode loop*  plays by itself like a GIF, without sound`); return true }
      settings.infomode = mode
      saveSettings()
      await reply(`Info video mode is now *${mode}*.`)
      return true
    }
    case 'aistatus': {
      if (!isOwner(message, jid)) { await reply('Only the bot owner can see that.'); return false }
      const cfg = await aiConfig()
      const wait = Math.ceil((pollinationsBlockedUntil - Date.now()) / 1000)
      await reply([
        '*AI SETUP*',
        '',
        `*Gemini key*   ${cfg.gemini ? 'set' : 'not set'}   (chat and -see)`,
        `*Groq key*   ${cfg.groq ? 'set' : 'not set'}   (chat, -see and -hear: one Groq key makes every AI command work)`,
        `*Free chat*   ${wait > 0 ? `cooling down, ${wait}s` : 'ready'}`,
        '',
        'The free chat allows one answer every 45 seconds. For unlimited chat, make free keys at aistudio.google.com and console.groq.com, put them in a file called *yuki_keys.json* next to this script like this, then restart Yuki:',
        '',
        '{ "gemini": "your key", "groq": "your key" }'
      ].join('\n'))
      return true
    }
    case 'imagine':
    case 'art': {
      const prompt = args.trim()
      if (!prompt) { await reply('Describe what you want to see:\n*-imagine a neon city in the rain, anime style*'); return false }
      await reply('Drawing it now. This takes 10 to 40 seconds.')
      try {
        const picture = await limited(() => generateImage(prompt))
        await sock.sendMessage(jid, { image: picture, caption: prompt.slice(0, 200) }, { quoted: message })
        return true
      } catch (error) {
        console.error('Imagine failed:', error.message)
        await reply(error.code === 'BUSY' ? 'Yuki is busy right now. Try again in a minute.' : 'The image maker is busy or refused that idea. Try again, or describe it differently.')
        return false
      }
    }
    case 'summary':
    case 'recap': {
      if (!isGroup(jid)) { await reply('Use *-summary* inside a group.'); return false }
      return adminOnly(sock, jid, message, async () => {
        const count = Math.min(Math.max(parseInt(args, 10) || 100, 20), 300)
        const list = (groupLog.get(jid) ?? []).slice(-count)
        if (list.length < 10) { await reply('I haven’t seen enough messages in this group yet. I only read messages while I’m online.'); return false }
        const transcript = list.map(item => `${item.name}: ${item.text}`).join('\n').slice(-7000)
        try {
          const answer = await askFreeAI([
            { role: 'system', content: 'You summarise group chats. Write a short, clear catch-up for someone who missed the conversation: the main topics, who said or decided what, and anything people are waiting on. Use short plain bullet points with names. Reply in the language the group uses. No emojis.' },
            { role: 'user', content: transcript }
          ])
          await sock.sendMessage(jid, { text: `*CHAT SUMMARY*  (last ${list.length} messages)\n\n${answer.slice(0, 3000)}` }, { quoted: await adCard('Chat Summary') })
          return true
        } catch (error) {
          console.error('Summary failed:', error.message)
          await reply('I couldn’t write the summary right now. Try again in a bit.')
          return false
        }
      })
    }
    case 'meme': {
      const [top, bottom = ''] = args.split('|').map(part => part.trim())
      if (!top) { await reply('Reply to a picture with *-meme top text | bottom text*\nExample: *-meme when the bot works | first try*'); return false }
      try {
        const input = await pictureFor(sock, jid, message, '')
        await sock.sendMessage(jid, { image: await limited(() => makeMeme(input, top.slice(0, 80), bottom.slice(0, 80))) }, { quoted: message })
        return true
      } catch (error) {
        console.error('Meme failed:', error.message)
        await reply(OLD_MEDIA_RE.test(error.message) ? 'I can’t open that old picture anymore. Send it again and reply right away.' : 'Reply to a picture (or a sticker) with *-meme top text | bottom text*.')
        return false
      }
    }
    case 'poll': {
      const parts = args.split('|').map(part => part.trim()).filter(Boolean)
      if (parts.length < 3) { await reply('Use *-poll Question | option 1 | option 2 | option 3*\nExample: *-poll Pizza or burger? | Pizza | Burger*'); return false }
      const [question, ...options] = parts
      await sock.sendMessage(jid, { poll: { name: question.slice(0, 200), values: [...new Set(options.map(option => option.slice(0, 90)))].slice(0, 12), selectableCount: 1 } })
      return true
    }
    case 'remind': {
      const match = args.trim().match(/^(\d+(?:\.\d+)?)\s*(s|sec|secs|m|min|mins|h|hr|hrs|d)\b\s*(.*)$/i)
      if (!match) { await reply('Use *-remind 10m call mom*\nTimes: *30s*, *10m*, *2h*, *1d* (up to 24h). Reminders are lost if Yuki restarts.'); return false }
      const unit = match[2].toLowerCase()[0]
      const ms = Number(match[1]) * ({ s: 1000, m: 60_000, h: 3_600_000, d: 86_400_000 })[unit]
      if (!(ms >= 1000) || ms > 86_400_000) { await reply('Pick a time between 1 second and 24 hours.'); return false }
      const note = match[3].trim().slice(0, 300) || 'Time’s up!'
      setTimeout(() => {
        sock.sendMessage(jid, { text: `*Reminder* ${tagOf(sender)}\n${note}`, mentions: [sender] }, { quoted: message }).catch(() => sock.sendMessage(jid, { text: `*Reminder* ${tagOf(sender)}\n${note}`, mentions: [sender] }).catch(() => {}))
      }, ms)
      await reply(`Okay, I’ll remind you in *${match[1]}${unit}*.`)
      return true
    }
    case 'pp':
    case 'dp': {
      const target = resolveTargets(message, args)[0] ?? sender
      try {
        const url = await sock.profilePictureUrl(target, 'image')
        await sock.sendMessage(jid, { image: { url }, caption: `${tagOf(target)}`, mentions: [target] }, { quoted: message })
        return true
      } catch {
        await reply('That person has no profile photo, or it is hidden from Yuki.')
        return false
      }
    }
    case 'tomp3':
    case 'toaudio': {
      const ctx = contextOf(message.message)
      const own = unwrap(message.message)
      const quotedNode = ctx?.quotedMessage ? unwrap(ctx.quotedMessage) : null
      const has = node => node && (node.videoMessage || node.audioMessage)
      const node = has(own) ? own : quotedNode
      if (!has(node)) { await reply('Reply to a video or voice note with *-tomp3*.'); return false }
      const source = node === own ? message : quotedSource(jid, ctx)
      const folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-mp3-'))
      try {
        const buffer = await downloadMediaMessage(source, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
        const input = path.join(folder, 'in.bin')
        const output = path.join(folder, 'out.mp3')
        await writeFile(input, buffer)
        await limited(() => run(ffmpegPath || 'ffmpeg', ['-y', '-i', input, '-vn', '-t', '900', '-c:a', 'libmp3lame', '-b:a', '160k', output], { timeoutMs: 120_000 }))
        await sock.sendMessage(jid, { audio: await readFile(output), mimetype: 'audio/mpeg', ptt: false, fileName: 'audio.mp3' }, { quoted: message })
        return true
      } catch (error) {
        console.error('tomp3 failed:', error.message)
        await reply(OLD_MEDIA_RE.test(error.message) ? 'I can’t open that old file anymore. Send it again and reply right away.' : 'I couldn’t get audio out of that file.')
        return false
      } finally {
        await rm(folder, { recursive: true, force: true })
      }
    }
  }
  return false
}

// ---- extra commands: -ranks, -giveaway, -inactive, -afk, -qr, -calc, -define, -wiki, -currency, -yt ----
const MORE_COMMANDS = new Set(['ranks', 'tiers', 'giveaway', 'inactive', 'afk', 'qr', 'calc', 'define', 'dict', 'wiki', 'currency', 'convert', 'yt', 'ytsearch'])
const afkUsers = new Map() // "group|user" -> { reason, at }

const agoText = ms => {
  const m = Math.max(1, Math.round(ms / 60_000))
  return m < 60 ? `${m} min` : m < 1440 ? `${Math.floor(m / 60)} h ${m % 60} min` : `${Math.floor(m / 1440)} d`
}

async function makeTiersCard() {
  const sharp = (await import('sharp')).default
  const cells = TIERS.map((tier, i) => {
    const x = 36 + i * 136
    const next = TIERS[i + 1]
    return `${tierBadge(tier, x, 92, 0.95)}
<text x="${x + 47}" y="246" text-anchor="middle" font-size="21" font-weight="bold" font-family="${FONT}" fill="${tier.c1}">${tier.name}</text>
<text x="${x + 47}" y="272" text-anchor="middle" font-size="17" font-family="${FONT}" fill="#8892a6">${next ? `Lv ${tier.min} - ${next.min - 1}` : `Lv ${tier.min}+`}</text>`
  }).join('')
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="330"><rect width="1000" height="330" rx="28" fill="#14161c"/>
<text x="40" y="58" font-size="36" font-weight="bold" font-family="${FONT}" fill="#fff">Rank tiers</text>
<text x="40" y="84" font-size="18" font-family="${FONT}" fill="#8892a6">Chat to earn XP. A new tier sends a rank-up card to the group.</text>${cells}</svg>`
  return sharp(Buffer.from(svg)).png().toBuffer()
}

async function afkWatch(sock, jid, message, text) {
  if (!afkUsers.size) return
  const sender = message.key?.participant
  if (sender) {
    const mine = `${jid}|${idUser(sender)}`
    const entry = afkUsers.get(mine)
    if (entry && !/^[-.!]afk\b/i.test(text)) {
      afkUsers.delete(mine)
      await sock.sendMessage(jid, { text: `Welcome back ${tagOf(sender)}! You were AFK for ${agoText(Date.now() - entry.at)}.`, mentions: [sender] }, { quoted: message })
    }
  }
  const ctx = contextOf(message.message)
  const targets = new Set([...(ctx?.mentionedJid ?? []), ...(ctx?.quotedMessage && ctx?.participant ? [ctx.participant] : [])])
  for (const target of targets) {
    const entry = afkUsers.get(`${jid}|${idUser(target)}`)
    if (entry) await sock.sendMessage(jid, { text: `${tagOf(target)} is AFK${entry.reason ? `: ${entry.reason}` : ''} (${agoText(Date.now() - entry.at)} ago)`, mentions: [target] }, { quoted: message })
  }
}

async function handleMore(sock, jid, message, name, args) {
  const reply = (text, mentions) => sock.sendMessage(jid, mentions ? { text, mentions } : { text }, { quoted: message })
  const me = senderJidOf(sock, message, jid)
  const q = args.trim()
  try {
    switch (name) {
      case 'ranks':
      case 'tiers': {
        const lines = TIERS.map(tier => `${tier.name}: level ${tier.min}+`).join('\n')
        await sock.sendMessage(jid, { image: await limited(() => makeTiersCard()), caption: `*RANK TIERS*\n\n${lines}\n\n_Check yours with -rank, the top members with -top_` }, { quoted: message })
        return true
      }
      case 'afk': {
        if (!isGroup(jid)) { await reply('AFK works inside groups.'); return false }
        if (afkUsers.size > 500) afkUsers.delete(afkUsers.keys().next().value)
        afkUsers.set(`${jid}|${idUser(me)}`, { reason: q.slice(0, 100), at: Date.now() })
        await reply(`${tagOf(me)} is now AFK${q ? `: ${q.slice(0, 100)}` : ''}. I will tell people who tag you.`, [me])
        return true
      }
      case 'giveaway': {
        if (!isGroup(jid)) { await reply('Giveaways work inside groups.'); return false }
        return adminOnly(sock, jid, message, async () => {
          const count = Math.min(Math.max(parseInt(q, 10) || 1, 1), 10)
          const prize = q.replace(/^\d+\s*/, '').trim().slice(0, 100) || 'a surprise'
          const meta = await getGroupMeta(sock, jid)
          const inGroup = new Map()
          for (const p of meta.participants) for (const key of participantKeys(p)) inGroup.set(key, p.id)
          const mine = botKeys(sock)
          const pool = [...new Set(Object.keys(settings.activity?.[jid] ?? {}).map(id => inGroup.get(idUser(id))).filter(id => id && !mine.includes(idUser(id))))]
          if (pool.length < count) { await reply(`Not enough active members yet (${pool.length}). Yuki picks from people who chatted while it was online.`); return false }
          const winners = shuffled(pool).slice(0, count)
          await sock.sendMessage(jid, { text: `*GIVEAWAY*\n\nPrize: *${prize}*\n\n${winners.map((w, i) => `${i + 1}. ${tagOf(w)}`).join('\n')}\n\nCongratulations!`, mentions: winners }, { quoted: message })
          return true
        })
      }
      case 'inactive': {
        if (!isGroup(jid)) { await reply('Use *-inactive* inside a group.'); return false }
        return adminOnly(sock, jid, message, async () => {
          const meta = await getGroupMeta(sock, jid)
          const seen = new Set(Object.keys(settings.activity?.[jid] ?? {}).map(idUser))
          const mine = botKeys(sock)
          const quiet = meta.participants.filter(p => !participantKeys(p).some(key => seen.has(key) || mine.includes(key)))
          if (!quiet.length) { await reply('Everyone here has chatted at least once while Yuki was online.'); return true }
          const shown = quiet.slice(0, 40).map(p => p.id)
          await sock.sendMessage(jid, { text: `*SILENT MEMBERS (${quiet.length})*\nNo messages seen since Yuki started counting.\n\n${shown.map(id => `• ${tagOf(id)}`).join('\n')}${quiet.length > 40 ? `\n…and ${quiet.length - 40} more` : ''}`, mentions: shown }, { quoted: message })
          return true
        })
      }
      case 'qr': {
        const ctx = contextOf(message.message)
        const data = (q || (ctx?.quotedMessage ? textOf({ message: ctx.quotedMessage }) : '')).trim().slice(0, 500)
        if (!data) { await reply('Use *-qr text or link* and I make a QR code.'); return false }
        const image = await downloadBuffer(`https://api.qrserver.com/v1/create-qr-code/?size=600x600&margin=12&data=${encodeURIComponent(data)}`)
        await sock.sendMessage(jid, { image, caption: shortLabel(data, 80) }, { quoted: message })
        return true
      }
      case 'calc': {
        if (!q) { await reply('Use *-calc 2*(3+4)^2* or *-calc sqrt(144)/3*. You can use sin, cos, tan, sqrt, abs, ln, log, exp, pi, e.'); return false }
        let value
        try { value = compileMath(q)(0) } catch { await reply('I couldn’t read that. Example: *-calc (12+8)*3*'); return false }
        if (!Number.isFinite(value)) { await reply('That has no answer (division by zero or a bad value).'); return false }
        await reply(`*${q}*\n= *${+value.toPrecision(12)}*`)
        return true
      }
      case 'define':
      case 'dict': {
        const word = q.split(/\s+/)[0]?.toLowerCase()
        if (!word) { await reply('Use *-define word*'); return false }
        const response = await fetch(`https://api.dictionaryapi.dev/api/v2/entries/en/${encodeURIComponent(word)}`, { signal: AbortSignal.timeout(12_000) })
        if (!response.ok) { await reply(`No definition found for “${word}”.`); return false }
        const entry = (await response.json())?.[0]
        const lines = [`*${entry.word}*${entry.phonetic ? `  ${entry.phonetic}` : ''}`, '']
        for (const meaning of (entry.meanings ?? []).slice(0, 3)) {
          const def = meaning.definitions?.[0]
          if (!def) continue
          lines.push(`_${meaning.partOfSpeech}_  ${def.definition}`)
          if (def.example) lines.push(`Example: ${def.example}`)
          lines.push('')
        }
        await reply(lines.join('\n').trim().slice(0, 1500))
        return true
      }
      case 'wiki': {
        if (!q) { await reply('Use *-wiki topic*'); return false }
        const found = await (await fetch(`https://en.wikipedia.org/w/api.php?action=opensearch&search=${encodeURIComponent(q)}&limit=1&namespace=0&format=json`, { signal: AbortSignal.timeout(12_000) })).json()
        const title = found?.[1]?.[0]
        if (!title) { await reply(`Nothing found on Wikipedia for “${q.slice(0, 60)}”.`); return false }
        const response = await fetch(`https://en.wikipedia.org/api/rest_v1/page/summary/${encodeURIComponent(title.replace(/ /g, '_'))}`, { signal: AbortSignal.timeout(12_000) })
        if (!response.ok) { await reply('Wikipedia did not answer. Try again in a bit.'); return false }
        const page = await response.json()
        const caption = `*${page.title}*\n${page.description ? `_${page.description}_\n` : ''}\n${String(page.extract ?? '').slice(0, 650)}\n\n${page.content_urls?.desktop?.page ?? ''}`
        const picture = page.thumbnail?.source ? await downloadBuffer(page.thumbnail.source).catch(() => null) : null
        if (picture) await sock.sendMessage(jid, { image: picture, caption }, { quoted: message })
        else await reply(caption)
        return true
      }
      case 'currency':
      case 'convert': {
        const match = q.match(/^(\d+(?:[.,]\d+)?)\s*([a-z]{3})\s*(?:to|in|>|=)?\s*([a-z]{3})$/i)
        if (!match) { await reply('Use *-currency 100 usd lkr*'); return false }
        const amount = Number(match[1].replace(',', '.'))
        const from = match[2].toUpperCase()
        const to = match[3].toUpperCase()
        const data = await (await fetch(`https://open.er-api.com/v6/latest/${from}`, { signal: AbortSignal.timeout(12_000) })).json()
        const rate = data?.rates?.[to]
        if (!rate) { await reply('I don’t know one of those currency codes.'); return false }
        await reply(`*${amount.toLocaleString('en-US')} ${from}*\n= *${(amount * rate).toLocaleString('en-US', { maximumFractionDigits: 2 })} ${to}*\n\n_1 ${from} = ${+rate.toFixed(4)} ${to}_`)
        return true
      }
      case 'yt':
      case 'ytsearch': {
        if (!q) { await reply('Use *-yt search words* to get YouTube results, then *-d <link>* to download one.'); return false }
        const data = await limited(() => ytDlpJson(['--dump-single-json', '--flat-playlist', '--no-warnings', `ytsearch6:${q}`], { timeoutMs: 30_000 }))
        const entries = (data.entries ?? []).filter(entry => entry?.id).slice(0, 6)
        if (!entries.length) { await reply('No videos found.'); return false }
        const lines = entries.map((entry, i) => `${i + 1}. *${String(entry.title ?? '').slice(0, 70)}*\n${[entry.channel || entry.uploader, fmtDuration(entry.duration), fmtCount(entry.view_count) && `${fmtCount(entry.view_count)} views`].filter(Boolean).join('  •  ')}\nhttps://youtu.be/${entry.id}`)
        await reply(`*YOUTUBE*  ${shortLabel(q, 40)}\n\n${lines.join('\n\n')}\n\n_Send *-d <link>* for the video or *-song <link>* for audio._`)
        return true
      }
    }
  } catch (error) {
    console.error(`Command ${name} failed:`, error.message)
    await reply(error.code === 'BUSY' ? 'Yuki is busy right now. Try again in a minute.' : 'That didn’t work right now. Try again in a bit.')
    return false
  }
  return false
}

// ---- group admin management --------------------------------------------------
const groupMetaCache = new Map() // jid -> { data, at }
const floodTracker = new Map()
const INVITE_LINK_RE = /chat\.whatsapp\.com\/[A-Za-z0-9]{10,}/i

const idUser = id => String(id ?? '').split('@')[0].split(':')[0]
const participantKeys = p => [p.id, p.jid, p.lid, p.phoneNumber].filter(Boolean).map(idUser)
const botKeys = sock => [sock.user?.id, sock.user?.lid, sock.user?.jid].filter(Boolean).map(idUser)

async function getGroupMeta(sock, jid, force = false) {
  const cached = groupMetaCache.get(jid)
  if (!force && cached && Date.now() - cached.at < 60_000) return cached.data
  const data = await sock.groupMetadata(jid)
  groupMetaCache.set(jid, { data, at: Date.now() })
  return data
}

const isAdminIn = (meta, keys) => meta.participants.some(p => p.admin && participantKeys(p).some(key => keys.includes(key)))
const isAdminTarget = (meta, jid) => isAdminIn(meta, [idUser(jid)])

async function getGroupContext(sock, message, jid) {
  const meta = await getGroupMeta(sock, jid)
  const fromMe = Boolean(message.key?.fromMe)
  const senderKeys = fromMe ? botKeys(sock) : [message.key?.participant, message.key?.participantAlt].filter(Boolean).map(idUser)
  const senderIsAdmin = fromMe || senderKeys.some(key => OWNER_NUMBERS.includes(key)) || isAdminIn(meta, senderKeys)
  const botIsAdmin = isAdminIn(meta, botKeys(sock))
  return { meta, senderKeys, senderIsAdmin, botIsAdmin }
}

function resolveTargets(message, args) {
  const ctx = contextOf(message.message)
  const mentioned = ctx?.mentionedJid ?? []
  if (mentioned.length) return [...new Set(mentioned)]
  if (ctx?.quotedMessage && ctx.participant) return [ctx.participant]
  return [...new Set((args.match(/\d{7,15}/g) ?? []).map(number => `${number}@s.whatsapp.net`))]
}

const tagOf = jid => `@${idUser(jid)}`
const parseOnOff = value => (/^(on|enable|enabled|true|1)$/i.test(value) ? true : /^(off|disable|disabled|false|0)$/i.test(value) ? false : null)
const deleteMessage = (sock, jid, message) => (botDeleted.add(message.key?.id), sock.sendMessage(jid, { delete: message.key })).catch(error => console.warn('Delete failed:', error.message))

async function addWarn(sock, jid, targetJid, reason) {
  const cfg = groupCfg(jid)
  const key = idUser(targetJid)
  const max = cfg.maxWarns || 3
  const count = (cfg.warns[key] ?? 0) + 1
  if (count >= max) {
    delete cfg.warns[key]
    saveSettings()
    await sock.sendMessage(jid, { text: `${tagOf(targetJid)} reached ${max}/${max} warnings (${reason}). Removing them 👋`, mentions: [targetJid] })
    try { await sock.groupParticipantsUpdate(jid, [targetJid], 'remove') }
    catch (error) { await sock.sendMessage(jid, { text: 'I tried to remove them but WhatsApp refused. Am I still an admin?' }) }
    return
  }
  cfg.warns[key] = count
  saveSettings()
  await sock.sendMessage(jid, { text: `⚠️ ${tagOf(targetJid)}, warning ${count}/${max}: ${reason}.`, mentions: [targetJid] })
}

async function runAutoMod(sock, jid, message, text) {
  const cfg = groupCfg(jid)
  if (!cfg.antilink && !cfg.antispam) return false
  const sender = message.key?.participant ?? message.key?.participantAlt
  if (!sender) return false
  let group
  try { group = await getGroupContext(sock, message, jid) } catch { return false }
  if (group.senderIsAdmin || !group.botIsAdmin) return false

  if (cfg.antilink && INVITE_LINK_RE.test(text)) {
    await deleteMessage(sock, jid, message)
    await addWarn(sock, jid, sender, 'group invite links are not allowed here')
    return true
  }
  if (cfg.antispam) {
    const key = `${jid}|${idUser(sender)}`
    const now = Date.now()
    const recent = (floodTracker.get(key) ?? []).filter(time => now - time < 8000)
    recent.push(now)
    floodTracker.set(key, recent)
    while (floodTracker.size > 1000) floodTracker.delete(floodTracker.keys().next().value)
    if (recent.length >= 8) {
      floodTracker.set(key, [])
      await deleteMessage(sock, jid, message)
      await addWarn(sock, jid, sender, 'please slow down, that looks like spam')
      return true
    }
  }
  return false
}

async function handleGroupParticipants(sock, { id, participants, action }) {
  groupMetaCache.delete(id)
  if (action !== 'add' && action !== 'remove') return
  const cfg = groupCfg(id)
  if (!(action === 'add' ? cfg.welcome : cfg.goodbye)) return
  const mine = botKeys(sock)
  const jids = (participants ?? [])
    .map(p => (typeof p === 'string' ? p : p?.id || p?.phoneNumber))
    .filter(Boolean)
    .filter(jid => !mine.includes(idUser(jid)))
  if (!jids.length) return
  let subject = 'the group'
  try { subject = (await getGroupMeta(sock, id, true)).subject || subject } catch {}
  const tags = jids.map(tagOf).join(' ')
  const text = action === 'add'
    ? `Welcome to *${subject}*, ${tags}! 🎉\nSay hi and be nice.`
    : `${tags} left the group. Bye 👋`
  await sock.sendMessage(id, { text, mentions: jids })
}

// ---- tap menus (WhatsApp polls act as buttons) --------------------------------
// Real WhatsApp buttons are blocked for normal accounts, but polls work everywhere.
const pollRegistry = new Map() // pollId -> { kind: 'menu' | 'panel', jid }
const seenVotes = new Set()
const MENU_CHOICES = ['🖼 Make a sticker', '🎧 Download audio', '📌 Pinterest pictures', '👑 Group admin menu']
const PANEL_CHOICES = ['👋 Toggle welcome', '🚪 Toggle goodbye', '🔗 Toggle anti-link', '🚫 Toggle anti-spam', '🔇 Mute group', '🔊 Unmute group', '📋 Show settings']

function menuAnswer(option) {
  if (option === MENU_CHOICES[0]) return 'Send a photo/video/GIF with *-s* as the caption, or reply to one with *-s*.\nFor a link: send *-s*, then the link, then the start second.'
  if (option === MENU_CHOICES[1]) return 'Send *-d <link>* for a video, *-d song name* for a song with details, or *-song <link>* for audio.'
  if (option === MENU_CHOICES[2]) return 'Use *-get pic cats* for pictures, *-p cats* for picture stickers, or *-p video cats* for video stickers.'
  if (option === MENU_CHOICES[3]) return 'Use *-help admin* (group admins only) ✨'
  return 'Try *-help* ✨'
}

function registerPoll(sent, data) {
  if (!sent?.key?.id) return
  pollRegistry.set(sent.key.id, data)
  while (pollRegistry.size > 100) pollRegistry.delete(pollRegistry.keys().next().value)
}

async function sendTapMenu(sock, jid, message) {
  return sendHelp(sock, jid, message)
}

async function sendPanel(sock, jid, message) {
  const cfg = groupCfg(jid)
  const flag = value => (value ? '✅ on' : '❌ off')
  await sock.sendMessage(jid, {
    text: `👑 *Yuki Group Panel*\nWelcome: ${flag(cfg.welcome)}\nGoodbye: ${flag(cfg.goodbye)}\nAnti-link: ${flag(cfg.antilink)}\nAnti-spam: ${flag(cfg.antispam)}\n\n*Change settings (admins only):*\n-panel welcome on/off\n-panel goodbye on/off\n-panel antilink on/off\n-panel antispam on/off\n\nUse *-mute* or *-unmute* for group chat controls.`
  }, { quoted: message })
  return true
}

async function onPollChoice(sock, entry, voterUser, voterJid, option) {
  const say = text => sock.sendMessage(entry.jid, { text: `@${voterUser} ${text}`, mentions: [voterJid] })
  if (entry.kind === 'menu') {
    await say(`\n${menuAnswer(option)}`)
    return
  }
  const meta = await getGroupMeta(sock, entry.jid)
  const voterIsAdmin = OWNER_NUMBERS.includes(voterUser) || isAdminIn(meta, [voterUser])
  if (!voterIsAdmin) {
    await say('only group admins can use this panel.')
    return
  }
  const botIsAdmin = isAdminIn(meta, botKeys(sock))
  const cfg = groupCfg(entry.jid)
  const toggle = async key => {
    cfg[key] = !cfg[key]
    saveSettings()
    await say(`${key} is now *${cfg[key] ? 'on' : 'off'}* ✅`)
  }
  if (option === PANEL_CHOICES[0]) return toggle('welcome')
  if (option === PANEL_CHOICES[1]) return toggle('goodbye')
  if (option === PANEL_CHOICES[2]) return toggle('antilink')
  if (option === PANEL_CHOICES[3]) return toggle('antispam')
  if (option === PANEL_CHOICES[4] || option === PANEL_CHOICES[5]) {
    if (!botIsAdmin) { await say('make Yuki a group admin first.'); return }
    const mute = option === PANEL_CHOICES[4]
    await sock.groupSettingUpdate(entry.jid, mute ? 'announcement' : 'not_announcement')
    await say(mute ? 'group muted 🔇 (only admins can send)' : 'group unmuted 🔊')
    return
  }
  if (option === PANEL_CHOICES[6]) {
    const flag = value => (value ? '✅ on' : '❌ off')
    await say(`\nWelcome: ${flag(cfg.welcome)}\nGoodbye: ${flag(cfg.goodbye)}\nAnti-link: ${flag(cfg.antilink)}\nAnti-spam: ${flag(cfg.antispam)}\nYuki is admin: ${botIsAdmin ? 'yes' : 'no'}`)
  }
}

async function handlePollUpdates(sock, events) {
  for (const { key, update } of events ?? []) {
    if (!update?.pollUpdates?.length) continue
    const entry = pollRegistry.get(key.id)
    const creation = sentStore.get(key.id)
    if (!entry || !creation) continue
    for (const pollUpdate of update.pollUpdates) {
      try {
        const aggregate = getAggregateVotesInPollMessage({ message: creation, pollUpdates: [pollUpdate] })
        for (const option of aggregate) {
          for (const voter of option.voters ?? []) {
            const voterUser = idUser(voter)
            const voteId = `${key.id}|${String(pollUpdate.senderTimestampMs)}|${voterUser}|${option.name}`
            if (seenVotes.has(voteId)) continue
            seenVotes.add(voteId)
            while (seenVotes.size > 500) seenVotes.delete(seenVotes.values().next().value)
            await onPollChoice(sock, entry, voterUser, voter, option.name)
          }
        }
      } catch (error) {
        console.warn('Poll vote skipped:', error.message)
      }
    }
  }
}

// ---- sticker reactions --------------------------------------------------------
function isOwner(message, jid) {
  if (message.key?.fromMe) return true
  const keys = [message.key?.participant, message.key?.participantAlt, isGroup(jid) ? null : jid, message.key?.remoteJidAlt].filter(Boolean).map(idUser)
  return keys.some(key => OWNER_NUMBERS.includes(key))
}

async function listReactionStickers(kind) {
  try {
    return (await readdir(path.join(REACTION_DIR, kind))).filter(name => /\.webp$/i.test(name)).map(name => path.join(REACTION_DIR, kind, name))
  } catch {
    return []
  }
}

async function getReactionStickerBuffers(kind) {
  const cached = reactionStickerCache.get(kind)
  if (cached && Date.now() - cached.at < 30_000) return cached.stickers
  const files = await listReactionStickers(kind)
  const stickers = (await Promise.all(files.map(file => readFile(file).catch(() => null)))).filter(Boolean)
  reactionStickerCache.set(kind, { at: Date.now(), stickers })
  return stickers
}

// Reaction kinds: ok (command worked), fail (command failed), wrong (unknown command).
// Reaction stickers come only from -addreact (no built-in defaults). With none saved, Yuki sends no sticker reaction.
const reactionUploads = new Map() // sticker file hash -> { stickerMessage, at }
const lastReactionAt = new Map() // chat -> time

// Uploads each reaction sticker to WhatsApp only once; later reactions reuse the upload (fast, no extra data).
async function getReactionUpload(sock, kind) {
  let stickers = await getReactionStickerBuffers(kind)
  if (!stickers.length && kind === 'wrong') stickers = await getReactionStickerBuffers('fail')
  if (!stickers.length) return null
  const sticker = stickers[Math.floor(Math.random() * stickers.length)]
  const key = `${sticker.length}:${sticker.subarray(0, 64).toString('base64')}:${sticker.subarray(-64).toString('base64')}`
  const cached = reactionUploads.get(key)
  if (cached && Date.now() - cached.at < 6 * 60 * 60_000) return { ...cached, sticker }
  const isAnimated = sticker.includes('ANIM')
  const { stickerMessage } = await prepareWAMessageMedia({ sticker, isAnimated, width: 512, height: 512 }, { upload: sock.waUploadToServer })
  const entry = { stickerMessage, isAnimated, at: Date.now() }
  reactionUploads.set(key, entry)
  while (reactionUploads.size > 40) reactionUploads.delete(reactionUploads.keys().next().value)
  return { ...entry, sticker }
}

async function sendStickerReaction(sock, message, kind) {
  if (!STICKER_REACTIONS || !message?.key) return false
  const jid = message.key.remoteJid
  const now = Date.now()
  if (now - (lastReactionAt.get(jid) ?? 0) < 1200) return false // never flood a busy group
  lastReactionAt.set(jid, now)
  while (lastReactionAt.size > 500) lastReactionAt.delete(lastReactionAt.keys().next().value)
  try {
    const entry = await getReactionUpload(sock, kind)
    if (!entry) return false
    if (STICKER_REACTION_MODE !== 'reply' && STICKER_REACTION_SUPPORTED) {
      const outgoing = generateWAMessageFromContent(jid, {
        stickerMessage: { ...entry.stickerMessage },
        messageContextInfo: { messageAssociation: { associationType: 11, parentMessageKey: message.key } }
      }, { userJid: sock.user.id })
      await sock.relayMessage(jid, outgoing.message, { messageId: outgoing.key.id })
      return true
    }
    if (STICKER_REACTION_MODE !== 'reply') return false
    // 'reply' mode: send the sticker as a normal quoted reply (works on every phone, but adds a message)
    await sock.sendMessage(jid, { sticker: entry.sticker, isAnimated: entry.isAnimated }, { quoted: message })
    return true
  } catch (error) {
    console.warn('Sticker reaction failed:', error.message)
    return false
  }
}

async function handleAddReaction(sock, jid, message, args) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  if (!isOwner(message, jid)) {
    await reply('Only the bot owner can add reaction stickers.')
    return false
  }
  const kind = /^(fail|bad|no)\b/i.test(args) ? 'fail' : /^(wrong|unknown|huh)\b/i.test(args) ? 'wrong' : 'ok'
  const ctx = contextOf(message.message)
  const node = ctx?.quotedMessage ? unwrap(ctx.quotedMessage) : null
  if (!node?.stickerMessage) {
    await reply('Reply to a sticker with *-addreact ok* (command worked), *-addreact fail* (command failed) or *-addreact wrong* (unknown command).')
    return false
  }
  try {
    const buffer = await downloadMediaMessage(
      { key: { remoteJid: jid, id: ctx.stanzaId, participant: ctx.participant, fromMe: false }, message: ctx.quotedMessage },
      'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage }
    )
    await mkdir(path.join(REACTION_DIR, kind), { recursive: true })
    await writeFile(path.join(REACTION_DIR, kind, `${Date.now()}.webp`), buffer)
    reactionStickerCache.delete(kind)
    const count = (await listReactionStickers(kind)).length
    await reply(`Saved ✅ I now have ${count} “${kind}” reaction sticker${count === 1 ? '' : 's'}.`)
    return true
  } catch (error) {
    console.error('Add reaction sticker failed:', error.message)
    await reply('I couldn’t save that sticker. Try another one.')
    return false
  }
}

const TAKE_PACK = 'Yuki • KITTY'
const TAKE_AUTHOR = 'KITTY'

// Rewrites the WhatsApp sticker-pack EXIF inside an existing WebP without re-encoding it.
// Returns { sticker, isAnimated } or null when the file is not an extended WebP (caller falls back).
function restampSticker(webp, pack, author) {
  try {
    if (webp.length < 30 || webp.toString('ascii', 0, 4) !== 'RIFF' || webp.toString('ascii', 8, 12) !== 'WEBP') return null
    const chunks = []
    let hasVp8x = false
    let animated = false
    let offset = 12
    while (offset + 8 <= webp.length) {
      const fourcc = webp.toString('ascii', offset, offset + 4)
      const size = webp.readUInt32LE(offset + 4)
      const end = offset + 8 + size + (size % 2)
      if (end > webp.length + 1) return null
      if (fourcc === 'VP8X') {
        hasVp8x = true
        animated = Boolean(webp[offset + 8] & 0x02)
      }
      if (fourcc !== 'EXIF') chunks.push({ fourcc, data: Buffer.from(webp.subarray(offset + 8, offset + 8 + size)) })
      offset = end
    }
    if (!hasVp8x) return null

    const json = Buffer.from(JSON.stringify({
      'sticker-pack-id': `yuki.${Date.now().toString(36)}`,
      'sticker-pack-name': pack,
      'sticker-pack-publisher': author,
      emojis: []
    }), 'utf8')
    const header = Buffer.from([0x49, 0x49, 0x2a, 0x00, 0x08, 0x00, 0x00, 0x00, 0x01, 0x00, 0x41, 0x57, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x16, 0x00, 0x00, 0x00])
    header.writeUIntLE(json.length, 14, 4)
    chunks.push({ fourcc: 'EXIF', data: Buffer.concat([header, json]) })

    const parts = []
    for (const chunk of chunks) {
      if (chunk.fourcc === 'VP8X') chunk.data[0] |= 0x08 // EXIF flag
      const head = Buffer.alloc(8)
      head.write(chunk.fourcc, 0, 'ascii')
      head.writeUInt32LE(chunk.data.length, 4)
      parts.push(head, chunk.data)
      if (chunk.data.length % 2) parts.push(Buffer.alloc(1))
    }
    const body = Buffer.concat(parts)
    const riff = Buffer.alloc(12)
    riff.write('RIFF', 0, 'ascii')
    riff.writeUInt32LE(body.length + 4, 4)
    riff.write('WEBP', 8, 'ascii')
    return { sticker: Buffer.concat([riff, body]), isAnimated: animated }
  } catch {
    return null
  }
}

async function handleTakeSticker(sock, jid, message) {
  const ownNode = unwrap(message.message)
  const context = contextOf(message.message)
  const quotedNode = context?.quotedMessage ? unwrap(context.quotedMessage) : null
  const isOwnSticker = Boolean(ownNode.stickerMessage)
  const stickerNode = isOwnSticker ? ownNode : quotedNode
  if (!stickerNode?.stickerMessage) {
    await sock.sendMessage(jid, { text: 'Reply to a sticker with *-take* and I’ll copy it into the Yuki sticker pack (author: KITTY).' }, { quoted: message })
    return false
  }

  const source = isOwnSticker ? message : {
    key: { remoteJid: jid, id: context.stanzaId, participant: context.participant, fromMe: false },
    message: context.quotedMessage
  }
  try {
    const buffer = await downloadMediaMessage(source, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })

    // Fast path: only the pack/author metadata changes, so patch it into the existing WebP.
    // The slow path (full re-encode through wa-sticker-formatter) is only a fallback.
    let sticker = restampSticker(buffer, TAKE_PACK, TAKE_AUTHOR)
    if (!sticker) {
      sticker = await new Sticker(buffer, {
        pack: TAKE_PACK, author: TAKE_AUTHOR, type: StickerTypes.DEFAULT,
        quality: 82, maxSize: 100 * 1024
      }).toMessage()
      sticker = { sticker: sticker.sticker, isAnimated: sticker.isAnimated, width: 512, height: 512 }
    }
    const meta = stickerNode.stickerMessage
    sticker.width = meta.width || sticker.width || 512
    sticker.height = meta.height || sticker.height || 512

    const sound = meta.audioMessage
    if (sound) {
      try {
        // Reuse the original, already-uploaded audio: nothing to download or re-upload.
        await sendSoundSticker(sock, jid, {
          sticker: sticker.sticker, width: sticker.width, height: sticker.height,
          audioMessage: sound, waveform: sound.waveform
        })
        return true
      } catch (error) {
        console.warn('Reusing sticker sound failed, falling back to download:', error.message)
        try {
          const audio = await downloadMediaMessage(
            { key: source.key, message: { audioMessage: sound } },
            'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage }
          )
          await sendSoundSticker(sock, jid, {
            sticker: sticker.sticker, width: sticker.width, height: sticker.height,
            audio, seconds: sound.seconds ?? 9, waveform: sound.waveform
          })
          return true
        } catch (error2) {
          console.warn('Could not preserve sound on taken sticker:', error2.message)
          await sock.sendMessage(jid, { sticker: sticker.sticker, isAnimated: sticker.isAnimated }, { quoted: message })
          await sock.sendMessage(jid, { text: 'Copied the sticker artwork. WhatsApp would not let me copy its sound this time.' }, { quoted: message })
          return true
        }
      }
    }
    await sock.sendMessage(jid, { sticker: sticker.sticker, isAnimated: sticker.isAnimated }, { quoted: message })
    return true
  } catch (error) {
    console.error('Take sticker failed:', error.message)
    await sock.sendMessage(jid, { text: 'I couldn’t copy that sticker. Try replying to a regular sticker with *-take*.' }, { quoted: message })
    return false
  }
}

// ---- contact-card preview (the quoted "Yuki · Status / Contact" box above replies) --
// Optional: put a small square JPEG (~100x100) at ./card_thumb.jpg to show a picture on the right.
const CARD_THUMB_FILE = process.env.YUKI_CARD_THUMB || './card_thumb.jpg'
let cardThumbCache
async function getCardThumb() {
  if (cardThumbCache === undefined) cardThumbCache = await readFile(CARD_THUMB_FILE).catch(() => null)
  return cardThumbCache
}

async function brandCard(sock) {
  const number = idUser(sock.user?.id) || '0'
  const thumb = await getCardThumb()
  return {
    key: {
      remoteJid: 'status@broadcast', // makes the box say "Status"
      fromMe: false,
      id: `YUKI-CARD-${Date.now()}`,
      participant: '0@s.whatsapp.net'
    },
    message: {
      contactMessage: { // makes the box say "Contact"
        displayName: BOT_NAME,
        vcard: `BEGIN:VCARD\nVERSION:3.0\nN:;${BOT_NAME};;;\nFN:${BOT_NAME}\nTEL;type=CELL;waid=${number}:+${number}\nEND:VCARD`,
        ...(thumb ? { jpegThumbnail: thumb } : {})
      }
    }
  }
}

async function handlePing(sock, jid, message) {
  // One normal message. The time is measured from when WhatsApp stamped the incoming message.
  const sentAt = timestampSeconds(message) * 1000
  const raw = sentAt ? Date.now() - sentAt : 0
  const ms = raw > 0 && raw < 30_000 ? raw : 0
  await sock.sendMessage(jid, { text: `⏰ *Response Time* : ${ms || '<1'}ms` }, { quoted: await brandCard(sock) })
  return true
}

// ---- -owner: owner details card (verified-business style quote + ad-style preview) ----
const OWNER_NAME = 'Peter'
const OWNER_NUMBER = OWNER_NUMBERS[0]
const OWNER_PRETTY = '+94 76 352 5276'
const OWNER_SITE = HELP_LINK_URL

async function ownerCard() {
  const thumb = await getCardThumb()
  return {
    key: {
      remoteJid: 'status@broadcast',
      fromMe: false,
      id: `YUKI-OWNER-${Date.now()}`,
      participant: '0@s.whatsapp.net' // same as -ping: shows "WhatsApp Business ✓ • Status"
    },
    message: {
      contactMessage: {
        displayName: OWNER_NAME,
        vcard: `BEGIN:VCARD\nVERSION:3.0\nN:;${OWNER_NAME};;;\nFN:${OWNER_NAME}\nTEL;type=CELL;waid=${OWNER_NUMBER}:+${OWNER_NUMBER}\nEND:VCARD`,
        ...(thumb ? { jpegThumbnail: thumb } : {})
      }
    }
  }
}

async function handleOwner(sock, jid, message) {
  const picked = await chooseHelpImage().catch(() => null) // random Miku picture, sent as a real image
  const picture = picked?.image ?? [...helpImageBufferCache.values()].at(-1) ?? (await getCardThumb()) ?? null
  if (picked) {
    markHelpImageUsed(picked.id)
    reservedHelpImageIds.delete(picked.id)
  }
  const text = [
    '*YUKI OWNER*',
    '',
    `*Owner :* ${OWNER_NAME}`,
    `*Number :* ${OWNER_PRETTY}`,
    `*Chat :* wa.me/${OWNER_NUMBER}`
  ].join('\n')
  const quoted = await ownerCard()
  if (picture) await sock.sendMessage(jid, { image: picture, caption: text }, { quoted }).catch(() => sock.sendMessage(jid, { text }, { quoted }))
  else await sock.sendMessage(jid, { text }, { quoted })
  // tap-to-chat contact card
  await sock.sendMessage(jid, {
    contacts: {
      displayName: OWNER_NAME,
      contacts: [{
        vcard: `BEGIN:VCARD\nVERSION:3.0\nN:;${OWNER_NAME};;;\nFN:${OWNER_NAME}\nORG:Yuki Bot Owner;\nTEL;type=CELL;waid=${OWNER_NUMBER}:+${OWNER_NUMBER}\nURL:${OWNER_SITE}\nEND:VCARD`
      }]
    }
  }, { quoted: message })
  return true
}

// ---- -check: is a number on WhatsApp, and is it a Business account? -----------
async function handleCheck(sock, jid, message, args) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  let target = resolveTargets(message, args)[0] ?? (isGroup(jid) ? null : jid)
  if (!target) {
    await reply('*Number check*\n\nUse *-check 94771234567*, mention someone, or reply to their message.')
    return false
  }
  if (!target.endsWith('@s.whatsapp.net')) {
    await reply('I can only check phone numbers. Send the number like *-check 94771234567*.')
    return false
  }
  const number = idUser(target)
  try {
    const [found] = (await sock.onWhatsApp(`${number}@s.whatsapp.net`)) ?? []
    if (!found?.exists) {
      await reply(`*NUMBER CHECK*\n\n*Number :* +${number}\n*On WhatsApp :* No`)
      return true
    }
    let account = 'Personal'
    try { if (await sock.getBusinessProfile(found.jid)) account = 'Business' } catch {}
    await reply(`*NUMBER CHECK*\n\n*Number :* +${number}\n*On WhatsApp :* Yes\n*Account :* ${account}`)
    return true
  } catch (error) {
    console.error('Number check failed:', error.message)
    await reply('I couldn’t check that number right now. Try again in a moment.')
    return false
  }
}

// ---- -anime: find the anime from a screenshot / clip (trace.moe, free, no key) --
function fmtClock(seconds) {
  const total = Math.max(0, Math.round(Number(seconds) || 0))
  const m = Math.floor(total / 60)
  const s = total % 60
  return `${m}:${String(s).padStart(2, '0')}`
}

async function handleAnime(sock, jid, message) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  const media = findMedia(message, jid)
  if (!media) {
    await reply('*ANIME FINDER*\n\nSend or reply to an anime screenshot (or a short clip) with *-anime*.')
    return false
  }
  try {
    const buffer = await downloadMediaMessage(media.source, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
    if (!buffer?.length || buffer.length > 10 * 1024 * 1024) throw new Error('The file is empty or bigger than 10 MB.')
    const form = new FormData()
    form.append('image', new Blob([buffer]))
    const response = await fetch('https://api.trace.moe/search?anilistInfo&cutBorders', { method: 'POST', body: form, signal: AbortSignal.timeout(40_000) })
    if (!response.ok) throw new Error(`trace.moe returned HTTP ${response.status}`)
    const top = (await response.json()).result?.[0]
    if (!top) {
      await reply('I couldn’t find that anime. Try a clearer screenshot without borders or text.')
      return false
    }
    const names = top.anilist?.title ?? {}
    const title = names.english || names.romaji || names.native || String(top.filename ?? 'Unknown')
    const percent = Math.round((top.similarity ?? 0) * 100)
    const lines = ['*ANIME FOUND*', '', `*Name :* ${title}`]
    if (names.native && names.native !== title) lines.push(`*Japanese :* ${names.native}`)
    lines.push(`*Episode :* ${top.episode ?? 'Unknown'}`, `*Scene at :* ${fmtClock(top.from)}`, `*Match :* ${percent}%`)
    if (percent < 85) lines.push('', '_Low match, this might be the wrong anime._')
    const caption = lines.join('\n')
    if (!top.anilist?.isAdult && top.video) {
      try {
        const clip = await fetch(`${top.video}${top.video.includes('?') ? '&' : '?'}size=m`, { signal: AbortSignal.timeout(30_000) })
        const data = Buffer.from(await clip.arrayBuffer())
        if (clip.ok && data.length && data.length < 8 * 1024 * 1024) {
          await sock.sendMessage(jid, { video: data, mimetype: 'video/mp4', caption }, { quoted: message })
          return true
        }
      } catch (error) {
        console.warn('Anime preview clip failed:', error.message)
      }
    }
    await reply(caption)
    return true
  } catch (error) {
    console.error('Anime search failed:', error.message)
    if (OLD_MEDIA_RE.test(error.message)) await reply('I can’t open that old picture anymore. Send it again with *-anime* as the caption.')
    else await reply('I couldn’t search for that one right now. Try again in a little bit.')
    return false
  }
}

// ---- -clip <link> <start> <end>: download only a part of a video ---------------
function parseClock(value) {
  const parts = String(value ?? '').split(':').map(Number)
  if (!parts.length || parts.length > 3 || parts.some(n => !Number.isFinite(n) || n < 0)) return null
  return parts.reduce((total, n) => total * 60 + n, 0)
}

async function handleClip(sock, jid, message, args) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  const url = extractUrls(args)[0] ?? resolveLink(message, '')
  const rest = args.replace(/https?:\/\/\S+/gi, '').trim().split(/\s+/).filter(Boolean)
  const start = parseClock(rest[0])
  const end = parseClock(rest[1])
  if (!url || start == null || end == null) {
    await reply('*CLIP*\n\nUse *-clip <link> 1:20 1:45* to get only that part of a video (max 90 seconds).')
    return false
  }
  if (end <= start) { await reply('The end time must be after the start time.'); return false }
  if (end - start > 90) { await reply('Clips can be up to 90 seconds long.'); return false }
  const folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-clip-'))
  try {
    await reply(`Cutting ${fmtClock(start)} to ${fmtClock(end)}… ✂️`)
    await limited(() => runYtDlp([
      '--no-playlist', '--no-progress', '--no-warnings',
      '--download-sections', `*${start}-${end}`, '--force-keyframes-at-cuts',
      '--socket-timeout', '15', '--retries', '2',
      '--ffmpeg-location', ffmpegPath || 'ffmpeg',
      '-f', 'bv*+ba/b', '-S', 'vcodec:h264,res:720,acodec:m4a', // h264 needs no conversion
      '--merge-output-format', 'mp4',
      '-o', path.join(folder, 'clip.%(ext)s'), url
    ], { timeoutMs: 240_000 }))
    const name = (await readdir(folder)).find(file => /^clip\.(mp4|mkv|webm|mov|m4v)$/i.test(file))
    if (!name) throw new Error('The downloader did not produce a video file.')
    const filePath = await ensureWhatsAppMp4({ info: {}, filePath: path.join(folder, name), folder })
    if ((await stat(filePath)).size > MAX_VIDEO_MB * 1024 * 1024) throw new Error(`Video is larger than ${MAX_VIDEO_MB} MB`)
    await sock.sendMessage(jid, { video: await readFile(filePath), mimetype: 'video/mp4' }, { quoted: message })
    return true
  } catch (error) {
    console.error('Clip error:', error.message)
    await reply(friendlyDownloadError(error, 'video'))
    return false
  } finally {
    await rm(folder, { recursive: true, force: true })
  }
}

// ---- -shazam: name a song from audio (python shazamio, no key) -----------------
const SHAZAM_SCRIPT = `import sys, json, asyncio
from shazamio import Shazam
async def main():
    shazam = Shazam()
    out = await shazam.recognize(sys.argv[1])
    track = out.get('track')
    print(json.dumps({'title': track.get('title'), 'artist': track.get('subtitle')} if track else {}))
asyncio.run(main())
`
const PYTHON_CANDIDATES = [['python', []], ['py', []], ['python3', []]]

async function handleShazam(sock, jid, message) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  const ctx = contextOf(message.message)
  const quotedNode = ctx?.quotedMessage ? unwrap(ctx.quotedMessage) : null
  const ownNode = unwrap(message.message)
  const hasMedia = node => node && (node.audioMessage || node.videoMessage)
  const node = hasMedia(ownNode) ? ownNode : quotedNode
  if (!hasMedia(node)) {
    await reply('*SONG FINDER*\n\nReply to a song, a video or a voice note with *-shazam*.')
    return false
  }
  const source = node === ownNode ? message : quotedSource(jid, ctx)
  const folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-shazam-'))
  try {
    const buffer = await downloadMediaMessage(source, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
    await writeFile(path.join(folder, 'in.bin'), buffer)
    const wav = path.join(folder, 'in.wav')
    await run(ffmpegPath || 'ffmpeg', ['-y', '-i', path.join(folder, 'in.bin'), '-t', '25', '-vn', '-ac', '1', '-ar', '44100', wav], { timeoutMs: 60_000 })
    const script = path.join(folder, 'shazam.py')
    await writeFile(script, SHAZAM_SCRIPT)
    let output = null
    let lastError = null
    for (const [exe, prefix] of PYTHON_CANDIDATES) {
      try { output = await runCapture(exe, [...prefix, script, wav], { timeoutMs: 60_000 }); break }
      catch (error) {
        lastError = error
        if (error.code === 'ENOENT') continue
        break
      }
    }
    if (output == null) throw lastError ?? new Error('Python was not found.')
    const result = JSON.parse(output.trim().split('\n').pop() || '{}')
    if (!result.title) {
      await reply('I couldn’t recognise that song. Try a longer or clearer part with less talking.')
      return false
    }
    await reply(`*SONG FOUND*\n\n*Song :* ${result.title}\n*Artist :* ${result.artist ?? 'Unknown'}\n\n_Send *-d ${result.title} ${result.artist ?? ''}* to download it._`.replace(/ \*\n/, '*\n'))
    return true
  } catch (error) {
    console.error('Shazam failed:', error.message)
    if (OLD_MEDIA_RE.test(error.message)) await reply('I can’t open that old audio anymore. Send it again with *-shazam* as the caption, or reply right after it arrives.')
    else if (/No module named|shazamio/i.test(error.message)) await reply('Yuki needs one thing installed on the host first: *python -m pip install shazamio*')
    else if (error.code === 'ENOENT' || /not found/i.test(error.message)) await reply('Yuki needs Python installed on the host for this command.')
    else await reply('I couldn’t check that song right now. Try again in a little bit.')
    return false
  } finally {
    await rm(folder, { recursive: true, force: true })
  }
}

// ---- Yuki chat: "yuki <question>" or -ai <question> (free, no key) --------------
const aiHistory = new Map() // chat -> [{ role, content }]
const aiCooldown = new Map()
const AI_SYSTEM = 'You are Yuki, a cute, friendly and funny bot made by KITTY (owner: Peter). Reply short (1 to 4 sentences), casual and warm. Reply in the same language the user writes (English, Sinhala or Singlish). Use emojis rarely. Never claim to be a human. If someone asks what you can do, tell them to send -help.'

// Tries a few free endpoints one after another (the free service changes often), and logs the
// real reason when one fails so the terminal shows what went wrong.
// Free AI. Without keys it uses Pollinations, which only allows ~1 answer per 45 seconds per network.
// For unlimited chat add free keys to yuki_keys.json:  { "gemini": "AIza...", "groq": "gsk_..." }  (or env GEMINI_API_KEY / GROQ_API_KEY)
const KEYS_FILE = './yuki_keys.json'
async function aiConfig() {
  let file = {}
  try { file = JSON.parse(await readFile(KEYS_FILE, 'utf8')) } catch { /* no keys file */ }
  return {
    gemini: process.env.GEMINI_API_KEY || file.gemini || '',
    groq: process.env.GROQ_API_KEY || file.groq || '',
    geminiModel: file.geminiModel || 'gemini-flash-latest',
    groqModel: file.groqModel || 'llama-3.3-70b-versatile',
    whisperModel: file.whisperModel || 'whisper-large-v3-turbo',
    groqVisionModel: file.groqVisionModel || 'meta-llama/llama-4-scout-17b-16e-instruct'
  }
}
const GEMINI_CHAT_URL = 'https://generativelanguage.googleapis.com/v1beta/openai/chat/completions'
let pollinationsBlockedUntil = 0
let aiTipAt = 0

async function askFreeAI(messages) {
  const cfg = await aiConfig()
  const failIfBad = async response => {
    if (!response.ok) throw new Error(`HTTP ${response.status} ${(await response.text().catch(() => '')).slice(0, 160)}`)
    return response
  }
  const chat = (url, key, model) => fetch(url, {
    method: 'POST',
    headers: { 'content-type': 'application/json', authorization: `Bearer ${key}` },
    body: JSON.stringify({ model, messages }),
    signal: AbortSignal.timeout(40_000)
  }).then(failIfBad).then(response => response.json()).then(data => data.choices?.[0]?.message?.content)
  const attempts = []
  if (cfg.gemini) {
    for (const model of [...new Set([cfg.geminiModel, 'gemini-2.5-flash', 'gemini-2.0-flash'])]) {
      attempts.push([`Gemini ${model}`, () => chat(GEMINI_CHAT_URL, cfg.gemini, model)])
    }
  }
  if (cfg.groq) attempts.push(['Groq', () => chat('https://api.groq.com/openai/v1/chat/completions', cfg.groq, cfg.groqModel)])
  const hasKey = attempts.length > 0
  if (Date.now() >= pollinationsBlockedUntil) {
    attempts.push(['Pollinations', async () => {
      const response = await fetch('https://text.pollinations.ai/openai', {
        method: 'POST', headers: { 'content-type': 'application/json' },
        body: JSON.stringify({ model: 'openai', messages }), signal: AbortSignal.timeout(40_000)
      })
      if (!response.ok) {
        const body = await response.text().catch(() => '')
        const wait = Number(body.match(/wait (\d+) seconds/i)?.[1]) || 0
        if (response.status === 402 || response.status === 429 || wait) pollinationsBlockedUntil = Date.now() + (wait || 45) * 1000
        throw new Error(`HTTP ${response.status} ${body.slice(0, 100)}`)
      }
      return (await response.json()).choices?.[0]?.message?.content
    }])
  }
  let lastError
  for (const [name, attempt] of attempts) {
    try {
      const answer = String(await attempt() ?? '').trim()
      if (answer) return answer.replace(/^Yuki:\s*/i, '')
    } catch (error) {
      lastError = error
      console.warn(`AI ${name} failed:`, String(error.message).slice(0, 160))
    }
  }
  const remaining = Math.ceil((pollinationsBlockedUntil - Date.now()) / 1000)
  if (!hasKey && remaining > 0) {
    if (Date.now() - aiTipAt > 10 * 60_000) {
      aiTipAt = Date.now()
      console.warn('Tip: the free AI allows 1 answer every 45 seconds. For unlimited chat add a free Groq or Gemini key to yuki_keys.json (see -aistatus).')
    }
    throw Object.assign(new Error('AI is rate limited'), { code: 'AI_LIMIT', wait: remaining })
  }
  throw lastError ?? new Error('Empty answer')
}

async function askVision(prompt, jpeg) {
  const cfg = await aiConfig()
  if (!cfg.gemini && !cfg.groq) throw Object.assign(new Error('No AI key'), { code: 'NO_KEY' })
  const content = [
    { type: 'text', text: prompt },
    { type: 'image_url', image_url: { url: `data:image/jpeg;base64,${jpeg.toString('base64')}` } }
  ]
  const tries = []
  if (cfg.gemini) for (const model of [...new Set([cfg.geminiModel, 'gemini-2.5-flash', 'gemini-2.0-flash'])]) tries.push(['Gemini ' + model, GEMINI_CHAT_URL, cfg.gemini, model])
  if (cfg.groq) tries.push(['Groq vision', 'https://api.groq.com/openai/v1/chat/completions', cfg.groq, cfg.groqVisionModel])
  let lastError
  for (const [label, url, key, model] of tries) {
    try {
      const response = await fetch(url, {
        method: 'POST',
        headers: { 'content-type': 'application/json', authorization: `Bearer ${key}` },
        body: JSON.stringify({ model, messages: [{ role: 'user', content }] }),
        signal: AbortSignal.timeout(60_000)
      })
      if (!response.ok) throw new Error(`HTTP ${response.status} ${(await response.text().catch(() => '')).slice(0, 140)}`)
      const answer = String((await response.json()).choices?.[0]?.message?.content ?? '').trim()
      if (answer) return answer
      throw new Error('empty answer')
    } catch (error) {
      lastError = error
      console.warn(`Vision ${label} failed:`, String(error.message).slice(0, 160))
    }
  }
  throw lastError ?? new Error('Vision failed')
}

async function transcribeAudio(buffer, fileName, mime) {
  const cfg = await aiConfig()
  if (!cfg.groq) throw Object.assign(new Error('No Groq key'), { code: 'NO_KEY' })
  const form = new FormData()
  form.append('file', new Blob([buffer], { type: mime }), fileName)
  form.append('model', cfg.whisperModel)
  form.append('response_format', 'json')
  const response = await fetch('https://api.groq.com/openai/v1/audio/transcriptions', {
    method: 'POST', headers: { authorization: `Bearer ${cfg.groq}` }, body: form, signal: AbortSignal.timeout(60_000)
  })
  if (!response.ok) throw new Error(`HTTP ${response.status} ${(await response.text().catch(() => '')).slice(0, 120)}`)
  return String((await response.json()).text ?? '').trim()
}

async function handleAI(sock, jid, message, question) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  if (!question) { await reply('Ask me something. Example: *yuki what is the capital of Japan?*'); return false }
  const who = messageScope(message, jid)
  if (Date.now() - (aiCooldown.get(who) ?? 0) < 4000) return false
  aiCooldown.set(who, Date.now())
  const history = aiHistory.get(jid) ?? []
  history.push({ role: 'user', content: question.slice(0, 1500) })
  try {
    if (!settings.offline) await sock.sendPresenceUpdate('composing', jid).catch(() => {})
    const answer = await askFreeAI([{ role: 'system', content: AI_SYSTEM }, ...history.slice(-8)])
    history.push({ role: 'assistant', content: answer.slice(0, 1500) })
    aiHistory.set(jid, history.slice(-10))
    while (aiHistory.size > 100) aiHistory.delete(aiHistory.keys().next().value)
    await reply(answer.slice(0, 3000))
    return true
  } catch (error) {
    history.pop()
    console.error('AI chat failed:', error.message)
    await reply(error.code === 'AI_LIMIT' ? `I’m getting a lot of questions right now. Ask me again in ${error.wait} seconds.` : 'Couldn’t answer right now, try again in a bit.')
    return false
  } finally {
    if (!settings.offline) sock.sendPresenceUpdate('paused', jid).catch(() => {})
  }
}

// ---- fun commands: -toimg, -ship, -truth, -dare -----------------------------
// -toimg: normal stickers become a picture, moving stickers become a short looping video.
async function webpToPng(buffer, folder) {
  try {
    const sharp = (await import('sharp')).default
    return await sharp(buffer).png().toBuffer()
  } catch (error) {
    console.warn('sharp is not available for -toimg, trying ffmpeg:', String(error.message).slice(0, 100))
  }
  const input = path.join(folder, 'in.webp')
  const output = path.join(folder, 'out.png')
  await writeFile(input, buffer)
  await run(ffmpegPath || 'ffmpeg', ['-y', '-i', input, '-frames:v', '1', output], { timeoutMs: 30_000 })
  return readFile(output)
}

async function animatedWebpToMp4(buffer, folder) {
  let sharp
  try { sharp = (await import('sharp')).default } catch { throw new Error('Moving stickers need the sharp package. On the host run: npm install sharp') }
  const output = path.join(folder, 'out.mp4')
  const encode = ['-vf', 'scale=trunc(iw/2)*2:trunc(ih/2)*2,format=yuv420p', '-c:v', 'libx264', '-preset', 'veryfast', '-crf', '26', '-movflags', '+faststart', output]
  try {
    // route 1: every frame becomes a picture (white background instead of black where the sticker is see-through)
    const meta = await sharp(buffer, { animated: true }).metadata()
    const pages = Math.min(meta.pages ?? 1, 150)
    if (pages < 2) throw new Error('only one frame')
    const delay = meta.delay?.find(value => value > 0) ?? 80
    const fps = Math.max(1, Math.min(30, Math.round(1000 / delay)))
    for (let i = 0; i < pages; i++) {
      await sharp(buffer, { page: i }).flatten({ background: '#ffffff' }).png().toFile(path.join(folder, `f${String(i).padStart(4, '0')}.png`))
    }
    await run(ffmpegPath || 'ffmpeg', ['-y', '-framerate', String(fps), '-i', path.join(folder, 'f%04d.png'), ...encode], { timeoutMs: 60_000 })
  } catch (frameError) {
    console.warn('toimg frame route failed, trying gif route:', frameError.message)
    // route 2: webp -> gif -> mp4
    const gif = await sharp(buffer, { animated: true }).gif().toBuffer()
    const input = path.join(folder, 'in.gif')
    await writeFile(input, gif)
    await run(ffmpegPath || 'ffmpeg', ['-y', '-i', input, ...encode], { timeoutMs: 60_000 })
  }
  return readFile(output)
}

async function handleToImage(sock, jid, message) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  const ctx = contextOf(message.message)
  const node = ctx?.quotedMessage ? unwrap(ctx.quotedMessage) : null
  if (!node?.stickerMessage) { await reply('Reply to a sticker with *-toimg* and I’ll turn it into a picture.'); return false }
  const folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-toimg-'))
  try {
    const buffer = await downloadMediaMessage(quotedSource(jid, ctx), 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
    const animated = Boolean(node.stickerMessage.isAnimated) || buffer.includes('ANIM')
    if (animated) {
      try {
        const video = await limited(() => animatedWebpToMp4(buffer, folder))
        await sock.sendMessage(jid, { video, mimetype: 'video/mp4', gifPlayback: true }, { quoted: message })
      } catch (animError) {
        if (animError.code === 'BUSY' || /sharp package/.test(animError.message)) throw animError
        console.warn('Moving sticker failed, sending its first frame instead:', animError.message)
        await sock.sendMessage(jid, { image: await webpToPng(buffer, folder), caption: 'Couldn’t make it move, here is the first frame.' }, { quoted: message })
      }
    } else {
      await sock.sendMessage(jid, { image: await webpToPng(buffer, folder) }, { quoted: message })
    }
    return true
  } catch (error) {
    console.error('toimg failed:', error.message)
    if (/sharp package/.test(error.message)) await reply(error.message)
    else if (OLD_MEDIA_RE.test(error.message)) await reply('I can’t open that old sticker anymore. Send it again and reply to it right away.')
    else if (error.code === 'BUSY') await reply('Yuki is busy right now. Try again in a minute.')
    else await reply(`I couldn’t turn that sticker into a picture. (${String(error.message).slice(0, 90)})`)
    return false
  } finally {
    await rm(folder, { recursive: true, force: true })
  }
}

const pickOne = list => list[Math.floor(Math.random() * list.length)]
const lastPicked = new Map()
function pickFresh(key, list) {
  let item = pickOne(list)
  for (let i = 0; i < 5 && item === lastPicked.get(key); i++) item = pickOne(list)
  lastPicked.set(key, item)
  return item
}

// ---- games: work in a private chat or a group; one round per chat -----------------
const gameRounds = new Map()
const TRIVIA = [
  { q: 'Which planet is known as the Red Planet?', a: ['mars'] },
  { q: 'What is the largest ocean on Earth?', a: ['pacific', 'pacific ocean'] },
  { q: 'What is the chemical symbol for gold?', a: ['au'] },
  { q: 'Which animal is the tallest living land animal?', a: ['giraffe'] },
  { q: 'How many continents are there?', a: ['7', 'seven'] },
  { q: 'What is the capital of Japan?', a: ['tokyo'] },
  { q: 'What is the capital of Sri Lanka (administrative)?', a: ['sri jayawardenepura kotte', 'kotte', 'sri jayewardenepura kotte'] },
  { q: 'Which gas do plants take in from the air?', a: ['carbon dioxide', 'co2'] },
  { q: 'How many bones does an adult human have?', a: ['206'] },
  { q: 'Who painted the Mona Lisa?', a: ['leonardo da vinci', 'da vinci', 'leonardo'] },
  { q: 'What is the hardest natural substance?', a: ['diamond'] },
  { q: 'Which is the smallest prime number?', a: ['2', 'two'] },
  { q: 'In Naruto, what is the name of the village Naruto is from?', a: ['konoha', 'hidden leaf', 'hidden leaf village'] },
  { q: 'In One Piece, what is Luffy’s dream?', a: ['pirate king', 'king of the pirates', 'to be pirate king'] },
  { q: 'Which Pokémon is number 25 in the Pokédex?', a: ['pikachu'] },
  { q: 'What block game lets you mine and craft in a world of cubes?', a: ['minecraft'] },
  { q: 'Who is the virtual singer with long turquoise twin-tails?', a: ['hatsune miku', 'miku'] },
  { q: 'What is the largest country in the world by area?', a: ['russia'] },
  { q: 'How many players are on a football (soccer) team on the pitch?', a: ['11', 'eleven'] },
  { q: 'Which country gifted the Statue of Liberty to the USA?', a: ['france'] },
  { q: 'What is H2O more commonly called?', a: ['water'] },
  { q: 'Which planet has the most famous rings?', a: ['saturn'] },
  { q: 'What is the fastest land animal?', a: ['cheetah'] },
  { q: 'How many strings does a standard guitar have?', a: ['6', 'six'] },
  { q: 'What is the currency of Japan?', a: ['yen'] },
  { q: 'Which element has the symbol O?', a: ['oxygen'] },
  { q: 'What do bees make?', a: ['honey'] },
  { q: 'Which is the longest river in the world (commonly cited)?', a: ['nile', 'the nile', 'nile river'] },
  { q: 'What is the square root of 144?', a: ['12', 'twelve'] },
  { q: 'Which animal is known as the king of the jungle?', a: ['lion'] }
]
const EMOJI_PUZZLES = [
  { q: '🦁👑', a: ['lion king', 'the lion king'] }, { q: '🕷️🧑', a: ['spider man', 'spiderman'] },
  { q: '🧊👸❄️', a: ['frozen'] }, { q: '🐠🔍', a: ['finding nemo', 'nemo'] },
  { q: '🏴‍☠️🚢🌊', a: ['pirates of the caribbean', 'one piece'] }, { q: '🧙‍♂️💍🌋', a: ['lord of the rings', 'lotr'] },
  { q: '🦇🧔', a: ['batman'] }, { q: '🚢🧊💔', a: ['titanic'] },
  { q: '🍥🦊🥷', a: ['naruto'] }, { q: '🏴‍☠️🍖👒', a: ['one piece'] },
  { q: '📓💀🍎', a: ['death note'] }, { q: '🗡️👹🎴', a: ['demon slayer'] },
  { q: '⚡🐭🔴', a: ['pokemon', 'pikachu'] }, { q: '🍄👨‍🔧', a: ['mario', 'super mario'] },
  { q: '⛏️🟩🟫', a: ['minecraft'] }, { q: '🧱👁️🏃', a: ['attack on titan', 'aot'] },
  { q: '🎤💙🌱', a: ['hatsune miku', 'miku'] }, { q: '🐉🔮⭐', a: ['dragon ball', 'dragon ball z', 'dbz'] },
  { q: '🏀⛹️🔥', a: ['slam dunk', 'basketball'] }, { q: '👻🔦🏚️', a: ['ghostbusters', 'ghost'] }
]
const HANGMAN_WORDS = ['anime', 'whatsapp', 'keyboard', 'dragon', 'pirate', 'rainbow', 'volcano', 'butterfly', 'adventure', 'galaxy', 'chocolate', 'football', 'zombie', 'samurai', 'treasure', 'castle', 'thunder', 'monster', 'pyramid', 'umbrella', 'diamond', 'lantern', 'vampire', 'penguin', 'camera', 'hologram', 'island', 'sunshine', 'detective', 'shadow']
const HANGMAN_ART = [
  '😀\n\n', '😀\n |\n', '😀\n/|\n', '😀\n/|\\\n', '😀\n/|\\\n/', '😀\n/|\\\n/ \\', '💀\n/|\\\n/ \\'
]
const TTT_LINES = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8], [0, 4, 8], [2, 4, 6]]
const TTT_NUMS = ['1️⃣', '2️⃣', '3️⃣', '4️⃣', '5️⃣', '6️⃣', '7️⃣', '8️⃣', '9️⃣']

function normalizeAnswer(value) { return String(value ?? '').toLowerCase().trim().replace(/[^a-z0-9 -]/g, '').replace(/\s+/g, ' ') }
const tttWinner = board => {
  for (const [a, b, c] of TTT_LINES) if (board[a] && board[a] === board[b] && board[a] === board[c]) return board[a]
  return null
}
function tttBotMove(board) {
  const find = mark => {
    for (const line of TTT_LINES) {
      const values = line.map(i => board[i])
      if (values.filter(v => v === mark).length === 2 && values.includes(null)) return line[values.indexOf(null)]
    }
    return -1
  }
  let move = find('O')
  if (move >= 0) return move
  move = find('X')
  if (move >= 0) return move
  if (board[4] === null) return 4
  return pickOne(board.map((v, i) => (v === null ? i : -1)).filter(i => i >= 0))
}
const tttRender = board => [0, 3, 6].map(row => board.slice(row, row + 3).map((v, i) => (v === 'X' ? '❌' : v === 'O' ? '⭕' : TTT_NUMS[row + i])).join(' ')).join('\n')
const hangmanMask = game => [...game.word].map(ch => (game.guessed.has(ch) ? ch.toUpperCase() : '_')).join(' ')

function senderKeysOf(sock, message, jid) {
  if (message.key?.fromMe) return botKeys(sock)
  return [message.key?.participant, message.key?.participantAlt, isGroup(jid) ? null : jid].filter(Boolean).map(idUser)
}
function senderJidOf(sock, message, jid) {
  return message.key?.fromMe ? `${idUser(sock.user?.id)}@s.whatsapp.net` : (message.key?.participant ?? jid)
}

const GAME_MENU = [
  '*YUKI GAMES*',
  '',
  '*-ttt* : tic tac toe vs Yuki',
  '*-ttt @user* : tic tac toe vs a friend, move with *-ttt 5*',
  '*-hangman* : guess the word, play with *-guess <letter or word>*',
  '*-trivia* : quiz question, answer with *-answer <text>*',
  '*-emoji* : guess the movie / anime from emojis, answer with *-answer*',
  '*-math* : fast math, first right *-answer* wins',
  '',
  '_-endgame stops the current round_'
].join('\n')

async function handleGame(sock, jid, message, name, args) {
  const reply = (text, mentions) => sock.sendMessage(jid, mentions ? { text, mentions } : { text }, { quoted: message })
  const qKey = `q:${jid}`
  const tttKey = `ttt:${jid}`
  const hangKey = `hang:${jid}`
  const me = senderJidOf(sock, message, jid)

  if (name === 'game' || name === 'games') { await reply(GAME_MENU); return true }

  if (name === 'endgame' || name === 'stopgame') {
    const had = gameRounds.delete(qKey) | gameRounds.delete(tttKey) | gameRounds.delete(hangKey)
    await reply(had ? 'Round stopped.' : 'There is no active round.')
    return true
  }

  if (name === 'trivia' || name === 'emoji' || name === 'math') {
    let round
    let text
    if (name === 'trivia') {
      const item = pickFresh(`trivia:${jid}`, TRIVIA)
      round = { type: 'trivia', answer: item.a }
      text = `*QUICK TRIVIA*\n\n${item.q}\n\nAnswer with *-answer <text>*`
    } else if (name === 'emoji') {
      const item = pickFresh(`emoji:${jid}`, EMOJI_PUZZLES)
      round = { type: 'emoji', answer: item.a }
      text = `*EMOJI GUESS*\n\n${item.q}\n\nWhat is it? Answer with *-answer <text>*`
    } else {
      const a = 2 + Math.floor(Math.random() * 30)
      const b = 2 + Math.floor(Math.random() * 12)
      const op = pickOne(['+', '-', '×'])
      const result = op === '+' ? a + b : op === '-' ? a - b : a * b
      round = { type: 'math', answer: [String(result)], startedAt: Date.now() }
      text = `*MATH RACE*\n\n${a} ${op} ${b} = ?\n\nFirst correct *-answer <number>* wins!`
    }
    gameRounds.set(qKey, round)
    await reply(text)
    return true
  }

  if (name === 'answer' || name === 'ans') {
    const round = gameRounds.get(qKey)
    if (!round) { await reply('There is no active question. Start one with *-trivia*, *-emoji* or *-math*.'); return false }
    if (!args.trim()) { await reply('Write your answer after the command: *-answer <text>*'); return false }
    const given = normalizeAnswer(args)
    if (round.answer.includes(given)) {
      gameRounds.delete(qKey)
      const extra = round.type === 'math' ? ` in ${((Date.now() - round.startedAt) / 1000).toFixed(1)}s` : ''
      await reply(`✅ ${tagOf(me)} got it${extra}! The answer was *${round.answer[0]}*.`, [me])
      return true
    }
    await reply('❌ Not that one. Try again!')
    return false
  }

  if (name === 'hangman' || name === 'hang') {
    const word = pickFresh(`hang:${jid}`, HANGMAN_WORDS)
    gameRounds.set(hangKey, { word, guessed: new Set(), wrong: 0 })
    await reply(`*HANGMAN*\n\n${HANGMAN_ART[0]}\n\n${hangmanMask({ word, guessed: new Set() })}\n\n${word.length} letters. Guess with *-guess <letter>* or *-guess <whole word>*. 6 mistakes allowed.`)
    return true
  }

  if (name === 'guess') {
    const game = gameRounds.get(hangKey)
    if (!game) { await reply('No hangman round is active. Start one with *-hangman*.'); return false }
    const guess = normalizeAnswer(args).replace(/ /g, '')
    if (!guess) { await reply('Use *-guess a* or *-guess <whole word>*.'); return false }
    if (guess.length > 1) {
      if (guess === game.word) {
        gameRounds.delete(hangKey)
        await reply(`🎉 ${tagOf(me)} guessed the word: *${game.word.toUpperCase()}*`, [me])
        return true
      }
      game.wrong++
    } else {
      if (game.guessed.has(guess)) { await reply(`*${guess.toUpperCase()}* was already guessed.`); return false }
      game.guessed.add(guess)
      if (!game.word.includes(guess)) game.wrong++
    }
    const mask = hangmanMask(game)
    if (!mask.includes('_')) {
      gameRounds.delete(hangKey)
      await reply(`🎉 Solved! The word was *${game.word.toUpperCase()}*`)
      return true
    }
    if (game.wrong >= 6) {
      gameRounds.delete(hangKey)
      await reply(`*HANGMAN*\n\n${HANGMAN_ART[6]}\n\n💀 Game over. The word was *${game.word.toUpperCase()}*`)
      return true
    }
    await reply(`*HANGMAN*\n\n${HANGMAN_ART[game.wrong]}\n\n${mask}\n\nMistakes: ${game.wrong}/6\nGuessed: ${[...game.guessed].sort().join(' ').toUpperCase() || '-'}`)
    return game.word.includes(guess) || guess.length > 1 ? true : true
  }

  if (name === 'ttt' || name === 'tictactoe') {
    const game = gameRounds.get(tttKey)
    const keys = senderKeysOf(sock, message, jid)
    const moveNumber = /^[1-9]$/.test(args.trim()) ? Number(args.trim()) : null

    if (moveNumber === null) {
      if (game && !/^(new|restart)\b/i.test(args.trim()) && !resolveTargets(message, args).length) {
        await reply(`*TIC TAC TOE*\n\n${tttRender(game.board)}\n\nTurn: ${game.turn === 'X' ? '❌' : '⭕'}. Play with *-ttt <1-9>*. Use *-endgame* to stop.`)
        return true
      }
      const target = isGroup(jid) ? resolveTargets(message, args).find(t => !botKeys(sock).includes(idUser(t))) : null
      if (target && keys.includes(idUser(target))) { await reply('You can’t play against yourself. Mention a friend, or use *-ttt* to play Yuki.'); return false }
      const fresh = {
        board: Array(9).fill(null), turn: 'X',
        players: { X: keys, O: target ? [idUser(target)] : null },
        jids: { X: me, O: target ?? null }
      }
      gameRounds.set(tttKey, fresh)
      const mentions = target ? [me, target] : undefined
      const header = target ? `${tagOf(me)} ❌  vs  ${tagOf(target)} ⭕` : 'You ❌  vs  Yuki ⭕'
      await reply(`*TIC TAC TOE*\n${header}\n\n${tttRender(fresh.board)}\n\n❌ goes first. Play with *-ttt <1-9>*.`, mentions)
      return true
    }

    if (!game) { await reply('No tic tac toe round is active. Start one with *-ttt* (vs Yuki) or *-ttt @user*.'); return false }
    const player = game.players[game.turn]
    if (player && !player.some(key => keys.includes(key))) { await reply('It is not your turn.'); return false }
    if (!player && game.turn === 'O') { await reply('Wait, Yuki is thinking.'); return false }
    const cell = moveNumber - 1
    if (game.board[cell]) { await reply('That spot is taken. Pick another number.'); return false }
    game.board[cell] = game.turn
    let winner = tttWinner(game.board)
    if (!winner && game.board.every(Boolean)) {
      gameRounds.delete(tttKey)
      await reply(`*TIC TAC TOE*\n\n${tttRender(game.board)}\n\n🤝 Draw!`)
      return true
    }
    if (!winner) {
      game.turn = game.turn === 'X' ? 'O' : 'X'
      if (game.turn === 'O' && !game.players.O) {
        game.board[tttBotMove(game.board)] = 'O'
        winner = tttWinner(game.board)
        if (!winner && game.board.every(Boolean)) {
          gameRounds.delete(tttKey)
          await reply(`*TIC TAC TOE*\n\n${tttRender(game.board)}\n\n🤝 Draw!`)
          return true
        }
        game.turn = 'X'
      }
    }
    if (winner) {
      gameRounds.delete(tttKey)
      const winnerJid = game.jids[winner]
      const who = winnerJid ? tagOf(winnerJid) : 'Yuki'
      await reply(`*TIC TAC TOE*\n\n${tttRender(game.board)}\n\n🏆 ${who} wins!`, winnerJid ? [winnerJid] : undefined)
      return true
    }
    const next = game.jids[game.turn]
    await reply(`*TIC TAC TOE*\n\n${tttRender(game.board)}\n\nTurn: ${game.turn === 'X' ? '❌' : '⭕'}${next ? ` ${tagOf(next)}` : ''}`, next ? [next] : undefined)
    return true
  }

  return false
}

// Runs a command only for the bot owner or a group admin.
async function adminOnly(sock, jid, message, task) {
  let allowed = isOwner(message, jid)
  if (!allowed && isGroup(jid)) {
    try { allowed = (await getGroupContext(sock, message, jid)).senderIsAdmin }
    catch (error) { console.warn('Admin check failed:', error.message) }
  }
  if (!allowed) {
    await sock.sendMessage(jid, { text: 'Only group admins can use that one.' }, { quoted: message })
    return false
  }
  return task()
}

async function handleAdminHelp(sock, jid, message) {
  let allowed = isOwner(message, jid)
  if (!allowed && isGroup(jid)) {
    try { allowed = (await getGroupContext(sock, message, jid)).senderIsAdmin }
    catch (error) { console.warn('Admin help check failed:', error.message) }
  }
  if (!allowed) {
    await sock.sendMessage(jid, { text: '🔒 Only group admins can open the admin menu.' }, { quoted: message })
    return false
  }
  await sock.sendMessage(jid, { text: ADMIN_HELP_TEXT }, { quoted: await brandCard(sock) })
  return true
}

// ---- auto status view + react ------------------------------------------------
const sleep = ms => new Promise(resolve => setTimeout(resolve, ms))
let recentStatusEmojis = []

function statusCfg() {
  settings.status ??= {}
  settings.status.view ??= true
  settings.status.react ??= true
  return settings.status
}

function pickStatusEmoji() {
  const pool = STATUS_REACT_EMOJIS.filter(emoji => !recentStatusEmojis.includes(emoji))
  const emoji = pool[Math.floor(Math.random() * pool.length)]
  recentStatusEmojis = [...recentStatusEmojis, emoji].slice(-5)
  return emoji
}

async function handleStatusUpdate(sock, message) {
  const cfg = statusCfg()
  if (!cfg.view && !cfg.react) return
  if (message.key?.fromMe || !message.message) return
  const kinds = Object.keys(message.message).filter(key => key !== 'senderKeyDistributionMessage' && key !== 'messageContextInfo')
  if (!kinds.length || message.message.protocolMessage || message.message.reactionMessage) return
  const poster = message.key?.participant ?? message.participant
  if (!poster) return
  if (cfg.view) {
    try { await sock.readMessages([message.key]) }
    catch (error) { console.warn('Status view failed:', error.message) }
  }
  if (!cfg.react) return
  const sentAt = timestampSeconds(message)
  if (sentAt && Date.now() / 1000 - sentAt > STATUS_REACT_MAX_AGE_S) return
  await sleep(1500 + Math.floor(Math.random() * 3500)) // small human-like delay
  try {
    const me = `${idUser(sock.user?.id)}@s.whatsapp.net`
    await sock.sendMessage('status@broadcast', { react: { text: pickStatusEmoji(), key: message.key } }, { statusJidList: [poster, me] })
  } catch (error) {
    console.warn('Status reaction failed:', error.message)
  }
}

async function handleAutoStatusCommand(sock, jid, message, args) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  if (!isOwner(message, jid)) {
    await reply('Only the bot owner can change status settings.')
    return false
  }
  const cfg = statusCfg()
  const flag = value => (value ? '✅ on' : '❌ off')
  const match = args.trim().match(/^(view|react)\s+(on|off)$/i)
  if (!match) {
    await reply(`📺 *Auto status*\nView: ${flag(cfg.view)}\nReact: ${flag(cfg.react)}\n\nChange with *-autostatus view on/off* or *-autostatus react on/off*.`)
    return true
  }
  const key = match[1].toLowerCase()
  cfg[key] = match[2].toLowerCase() === 'on'
  saveSettings()
  await reply(`Status ${key} is now *${cfg[key] ? 'on' : 'off'}* ✅`)
  return true
}

// ---- -st: post a video/photo to the owner's WhatsApp status in full quality ---
const STATUS_POST_COMMANDS = new Set(['st', 'poststatus', 'upstatus'])
const STATUS_SEGMENT_SECONDS = 30 // WhatsApp status videos are about 30 s each, so longer videos are split into parts
const STATUS_MAX_SECONDS = 300
const STATUS_MAX_UPLOAD_MB = 200
const STATUS_MAX_PART_MB = 48 // bigger files are re-encoded so the status upload does not fail
let statusAudienceCache = null

function statusAudience() {
  if (!statusAudienceCache) statusAudienceCache = new Set(settings.statusAudience ?? [])
  return statusAudienceCache
}

// Contacts Yuki has seen (contact sync + people who message the bot) can see the posted status.
function addStatusAudience(ids) {
  const set = statusAudience()
  const before = set.size
  for (const id of ids ?? []) {
    if (typeof id !== 'string' || !id.endsWith('@s.whatsapp.net')) continue
    set.add(`${idUser(id)}@s.whatsapp.net`)
  }
  if (set.size !== before) {
    settings.statusAudience = [...set]
    saveSettings()
  }
}

async function buildStatusAudience(sock, everyone) {
  const set = new Set(statusAudience())
  if (everyone) {
    try {
      const groups = await sock.groupFetchAllParticipating()
      for (const group of Object.values(groups ?? {})) {
        for (const participant of group.participants ?? []) {
          const id = participant.phoneNumber ?? participant.jid ?? participant.id
          if (typeof id === 'string' && id.endsWith('@s.whatsapp.net')) set.add(`${idUser(id)}@s.whatsapp.net`)
        }
      }
    } catch (error) {
      console.warn('Could not read group members for the status audience:', error.message)
    }
  }
  const me = `${idUser(sock.user?.id)}@s.whatsapp.net`
  const others = [...set].filter(jid => jid !== me)
  return { list: [...others, me], others: others.length }
}

async function probeVideo(file) {
  let text = ''
  try { await run(ffmpegPath || 'ffmpeg', ['-hide_banner', '-i', file], { timeoutMs: 30_000 }) }
  catch (error) { text = String(error.message) }
  const duration = text.match(/Duration:\s*(\d+):(\d+):(\d+(?:\.\d+)?)/)
  const video = text.match(/Video:\s*([a-z0-9_]+)[^\n]*?,\s*(\d{2,5})x(\d{2,5})/i)
  const audio = text.match(/Audio:\s*([a-z0-9_]+)/i)
  return {
    seconds: duration ? Number(duration[1]) * 3600 + Number(duration[2]) * 60 + Number(duration[3]) : 0,
    vcodec: video?.[1]?.toLowerCase() ?? null,
    width: video ? Number(video[2]) : null,
    height: video ? Number(video[3]) : null,
    acodec: audio?.[1]?.toLowerCase() ?? null
  }
}

// Picks the least destructive way to get WhatsApp-friendly mp4 parts:
//   original  → short, ordinary-resolution H.264/AAC mp4: sent untouched
//   remuxed   → short, ordinary-resolution H.264/AAC in another container: copied into mp4
//   transcoded→ 4K/high-bitrate, HEVC, long, or otherwise incompatible videos: H.264/AAC
//                with a bounded resolution/bitrate so WhatsApp viewers can play the status
async function buildStatusParts(input, ext, folder) {
  const ffmpeg = ffmpegPath || 'ffmpeg'
  const info = await probeVideo(input)
  const short = info.seconds > 0 && info.seconds <= STATUS_SEGMENT_SECONDS + 0.5
  const fits = (await stat(input)).size <= STATUS_MAX_PART_MB * 1024 * 1024
  // WhatsApp can show the sender an uploaded 4K status while other clients fail
  // to decode it. Keep the source untouched only up to 1080p; 4K is re-encoded
  // below to a widely supported H.264/AAC profile.
  const ordinaryResolution = (info.width ?? 0) <= 1920 && (info.height ?? 0) <= 1080
  if (info.vcodec === 'h264' && (!info.acodec || info.acodec === 'aac') && short && fits && ordinaryResolution) {
    if (ext === 'mp4') return { files: [input], info, mode: 'original' }
    const out = path.join(folder, 'part000.mp4')
    await run(ffmpeg, ['-y', '-i', input, '-c', 'copy', '-movflags', '+faststart', out], { timeoutMs: 120_000 })
    return { files: [out], info, mode: 'remuxed' }
  }
  const total = Math.min(info.seconds || STATUS_MAX_SECONDS, STATUS_MAX_SECONDS)
  await run(ffmpeg, [
    '-y', '-i', input, '-t', String(total),
    '-map', '0:v:0', '-map', '0:a:0?',
    '-vf', 'scale=min(1920\,iw):min(1080\,ih):force_original_aspect_ratio=decrease:force_divisible_by=2,format=yuv420p',
    '-c:v', 'libx264', '-preset', 'veryfast', '-profile:v', 'high', '-level', '4.1', '-crf', '18', '-maxrate', '8M', '-bufsize', '16M', '-pix_fmt', 'yuv420p',
    '-c:a', 'aac', '-b:a', '128k', '-ar', '48000', '-ac', '2',
    '-movflags', '+faststart',
    '-force_key_frames', `expr:gte(t,n_forced*${STATUS_SEGMENT_SECONDS})`,
    '-f', 'segment', '-segment_time', String(STATUS_SEGMENT_SECONDS), '-reset_timestamps', '1',
    '-segment_format_options', 'movflags=+faststart',
    path.join(folder, 'part%03d.mp4')
  ], { timeoutMs: 1_500_000 })
  const names = (await readdir(folder)).filter(name => /^part\d+\.mp4$/.test(name)).sort()
  if (!names.length) throw new Error('ffmpeg did not produce any video parts.')
  return {
    files: names.map(name => path.join(folder, name)),
    info,
    mode: 'transcoded',
    truncated: info.seconds > STATUS_MAX_SECONDS
  }
}

function extensionFor(node) {
  const mime = (node.videoMessage?.mimetype ?? node.documentMessage?.mimetype ?? '').toLowerCase()
  if (/quicktime/.test(mime)) return 'mov'
  if (/matroska/.test(mime)) return 'mkv'
  if (/webm/.test(mime)) return 'webm'
  if (/3gpp/.test(mime)) return '3gp'
  const fileExt = String(node.documentMessage?.fileName ?? '').match(/\.([a-z0-9]{2,4})$/i)?.[1]?.toLowerCase()
  return fileExt && !/^(jpe?g|png|webp)$/.test(fileExt) ? fileExt : 'mp4'
}

const STATUS_UPLOAD_USAGE = 'Send a video (best: as a *document/file*, so WhatsApp does not shrink it first) with *-st* as the caption, or reply to a video/photo with *-st*.\nAdd a caption after it: *-st my caption*. It is shown to everyone Yuki knows (your chats and group members). Use *-st only my caption* for just the people who already chatted with Yuki.'

async function handleStatusUpload(sock, jid, message, args) {
  const reply = text => sock.sendMessage(jid, { text }, { quoted: message })
  if (!isOwner(message, jid)) {
    await reply('Only the bot owner can post to the status.')
    return false
  }
  const media = findMedia(message, jid)
  if (!media) {
    await reply(`${STATUS_UPLOAD_USAGE}\n\nThe status is posted on the account Yuki is linked to: +${idUser(sock.user?.id)}.`)
    return false
  }
  const everyone = !/^only\b/i.test(args.trim()) // default: everyone Yuki knows (contacts + group members), so other people can watch it
  const caption = args.trim().replace(/^(?:all|only)\b\s*/i, '').slice(0, 700)
  let folder
  try {
    await reply(media.kind === 'video' ? 'Preparing your status in full quality… 🎞️ (long or 4K videos can take a minute)' : 'Posting your photo to the status… 📸')
    const buffer = await downloadMediaMessage(media.source, 'buffer', {}, { logger, reuploadRequest: sock.updateMediaMessage })
    if (!buffer?.length) throw new Error('The file was empty.')
    if (buffer.length > STATUS_MAX_UPLOAD_MB * 1024 * 1024) throw new Error(`The file is larger than ${STATUS_MAX_UPLOAD_MB} MB.`)
    const { list, others } = await buildStatusAudience(sock, everyone)
    const botNumber = idUser(sock.user?.id)
    const accountNote = OWNER_NUMBERS.includes(botNumber)
      ? ''
      : `\n⚠️ Yuki is linked to +${botNumber}, not your own number, so this went to *that* account’s status. To post on your own status, link Yuki with your number (WhatsApp → Linked devices → Link a device).`
    const audienceNote = others === 0
      ? '\nYuki doesn’t know any contacts yet, so only you can see it. Add Yuki to a group or chat with it first.'
      : ''

    if (media.kind === 'image') {
      await sock.sendMessage('status@broadcast', { image: buffer, ...(caption ? { caption } : {}) }, { statusJidList: list })
      await reply(`✅ Photo posted to your status.\n👥 Shown to ${others} contact${others === 1 ? '' : 's'}.${audienceNote}${accountNote}`)
      return true
    }

    folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-status-'))
    const ext = extensionFor(unwrap(media.source.message))
    const input = path.join(folder, `source.${ext}`)
    await writeFile(input, buffer)
    const parts = await buildStatusParts(input, ext, folder)
    const count = parts.files.length
    for (let i = 0; i < count; i++) {
      const video = await readFile(parts.files[i])
      const label = count > 1 ? `${caption ? `${caption} ` : ''}(${i + 1}/${count})` : caption
      await sock.sendMessage('status@broadcast', { video, mimetype: 'video/mp4', ...(label ? { caption: label } : {}) }, { statusJidList: list })
      if (i < count - 1) await sleep(2000)
    }
    const quality = parts.info.width ? `${parts.info.width}×${parts.info.height}` : 'original size'
    const how = parts.mode === 'original' ? ', sent untouched' : parts.mode === 'remuxed' ? ', no re-encode' : ', high-quality re-encode'
    await reply(`✅ Posted to your status${count > 1 ? ` in ${count} parts` : ''}: ${quality}${how}.\n👥 Shown to ${others} contact${others === 1 ? '' : 's'}.${parts.truncated ? `\n✂️ Only the first ${STATUS_MAX_SECONDS / 60} minutes were posted.` : ''}${audienceNote}${accountNote}`)
    return true
  } catch (error) {
    console.error('Status upload failed:', error)
    await reply(`I couldn’t post that to the status.\nReason: ${String(error?.message ?? error).slice(0, 200)}\nTry a shorter video, or send it as a file.`)
    return false
  } finally {
    if (folder) await rm(folder, { recursive: true, force: true })
  }
}

const GROUP_COMMANDS = new Set([
  'kick', 'remove', 'add', 'promote', 'demote', 'tagall', 'everyone', 'hidetag', 'mute', 'unmute', 'link', 'revoke',
  'warn', 'unwarn', 'warns', 'del', 'delete', 'antilink', 'antispam', 'welcome', 'goodbye', 'setname', 'setdesc',
  'groupinfo', 'admins', 'settings', 'panel'
])
const PUBLIC_GROUP_COMMANDS = new Set(['groupinfo', 'admins', 'warns'])
const BOT_ADMIN_COMMANDS = new Set(['kick', 'remove', 'add', 'promote', 'demote', 'mute', 'unmute', 'link', 'revoke', 'del', 'delete', 'setname', 'setdesc'])

async function handleGroupCommand(sock, jid, message, command) {
  const reply = (text, mentions) => sock.sendMessage(jid, mentions ? { text, mentions } : { text }, { quoted: message })
  if (!isGroup(jid)) {
    await reply('That command only works inside groups.')
    return false
  }
  let group
  try { group = await getGroupContext(sock, message, jid) }
  catch (error) {
    console.error('Group metadata error:', error.message)
    await reply('I couldn’t read this group’s info just now. Try again in a moment.')
    return false
  }
  const name = command.name
  const args = command.args
  const cfg = groupCfg(jid)
  const { meta } = group

  if (!PUBLIC_GROUP_COMMANDS.has(name) && !group.senderIsAdmin) {
    await reply('Only group admins can use that one.')
    return false
  }
  if (BOT_ADMIN_COMMANDS.has(name) && !group.botIsAdmin) {
    await reply('Make Yuki a group admin first, then try again.')
    return false
  }

  const mine = botKeys(sock)
  const isProtected = jid2 => mine.includes(idUser(jid2)) || isAdminTarget(meta, jid2)

  try {
    switch (name) {
      case 'kick':
      case 'remove': {
        const targets = resolveTargets(message, args)
        if (!targets.length) { await reply('Mention someone, reply to their message, or type their number: *-kick @user*'); return false }
        const allowed = targets.filter(t => !isProtected(t))
        if (!allowed.length) { await reply('I can’t remove admins or myself.'); return false }
        await sock.groupParticipantsUpdate(jid, allowed, 'remove')
        await reply(`Removed ${allowed.map(tagOf).join(' ')} 👋`, allowed)
        return true
      }
      case 'add': {
        const numbers = [...new Set(args.match(/\d{7,15}/g) ?? [])]
        if (!numbers.length) { await reply('Use *-add 94771234567* (country code, no + or spaces).'); return false }
        const result = await sock.groupParticipantsUpdate(jid, numbers.map(n => `${n}@s.whatsapp.net`), 'add')
        const lines = (result ?? []).map(item => {
          const who = `+${idUser(item.jid ?? item.content?.attrs?.jid ?? '')}`
          const status = String(item.status)
          if (status === '200') return `✅ ${who} added`
          if (status === '403') return `📨 ${who} needs an invite (privacy settings)`
          if (status === '408') return `⏳ ${who} left recently, can’t be re-added yet`
          if (status === '409') return `ℹ️ ${who} is already in the group`
          return `❌ ${who} failed (code ${status})`
        })
        await reply(lines.join('\n') || 'Done.')
        return true
      }
      case 'promote':
      case 'demote': {
        const targets = resolveTargets(message, args)
        if (!targets.length) { await reply(`Mention someone or reply to them: *-${name} @user*`); return false }
        const allowed = targets.filter(t => !mine.includes(idUser(t)))
        await sock.groupParticipantsUpdate(jid, allowed, name)
        await reply(`${name === 'promote' ? '⬆️ Promoted' : '⬇️ Demoted'} ${allowed.map(tagOf).join(' ')}`, allowed)
        return true
      }
      case 'tagall':
      case 'everyone': {
        const everyone = meta.participants.map(p => p.id)
        const lines = everyone.map(id => `• ${tagOf(id)}`).join('\n')
        await sock.sendMessage(jid, { text: `📢 *${args || 'Attention everyone!'}*\n\n${lines}`, mentions: everyone }, { quoted: message })
        return true
      }
      case 'hidetag': {
        const ctx = contextOf(message.message)
        const quotedText = ctx?.quotedMessage ? textOf(ctx.quotedMessage) : ''
        const text = args || quotedText
        if (!text) { await reply('Use *-hidetag your message*.'); return false }
        await sock.sendMessage(jid, { text, mentions: meta.participants.map(p => p.id) })
        return true
      }
      case 'mute':
        await sock.groupSettingUpdate(jid, 'announcement')
        await reply('🔇 Group muted. Only admins can send messages now.')
        return true
      case 'unmute':
        await sock.groupSettingUpdate(jid, 'not_announcement')
        await reply('🔊 Group unmuted. Everyone can send messages.')
        return true
      case 'link': {
        const code = await sock.groupInviteCode(jid)
        await reply(`🔗 https://chat.whatsapp.com/${code}`)
        return true
      }
      case 'revoke': {
        await sock.groupRevokeInvite(jid)
        await reply('The old invite link is dead. Use *-link* for the new one.')
        return true
      }
      case 'del':
      case 'delete': {
        const ctx = contextOf(message.message)
        if (!ctx?.stanzaId) { await reply('Reply to the message you want deleted with *-del*.'); return false }
        botDeleted.add(ctx.stanzaId)
        await sock.sendMessage(jid, { delete: { remoteJid: jid, id: ctx.stanzaId, fromMe: false, participant: ctx.participant } })
        await deleteMessage(sock, jid, message)
        return true
      }
      case 'warn': {
        const targets = resolveTargets(message, args)
        if (!targets.length) { await reply('Mention someone or reply to them: *-warn @user reason*'); return false }
        const target = targets[0]
        if (isProtected(target)) { await reply('I can’t warn admins or myself.'); return false }
        const reason = args.replace(/@\d+/g, '').replace(/\d{7,15}/g, '').trim() || 'please follow the group rules'
        await addWarn(sock, jid, target, reason)
        return true
      }
      case 'unwarn': {
        const targets = resolveTargets(message, args)
        if (!targets.length) { await reply('Mention someone or reply to them: *-unwarn @user*'); return false }
        const key = idUser(targets[0])
        const left = Math.max((cfg.warns[key] ?? 0) - 1, 0)
        if (left) cfg.warns[key] = left
        else delete cfg.warns[key]
        saveSettings()
        await reply(`${tagOf(targets[0])} now has ${left}/${cfg.maxWarns} warnings.`, [targets[0]])
        return true
      }
      case 'warns': {
        const targets = resolveTargets(message, args)
        const target = targets[0] ?? message.key?.participant ?? null
        if (!target) { await reply('Mention someone to see their warnings.'); return false }
        await reply(`${tagOf(target)} has ${cfg.warns[idUser(target)] ?? 0}/${cfg.maxWarns} warnings.`, [target])
        return true
      }
      case 'antilink':
      case 'antispam':
      case 'welcome':
      case 'goodbye': {
        const value = parseOnOff(args.trim())
        if (value === null) { await reply(`Use *-${name} on* or *-${name} off*. Right now it is *${cfg[name] ? 'on' : 'off'}*.`); return false }
        if ((name === 'antilink' || name === 'antispam') && value && !group.botIsAdmin) {
          await reply('Turned on, but Yuki must be a group admin to delete messages and remove people.')
        }
        cfg[name] = value
        saveSettings()
        await reply(`${name} is now *${value ? 'on' : 'off'}* ✅`)
        return true
      }
      case 'setname': {
        if (!args) { await reply('Use *-setname new group name*.'); return false }
        await sock.groupUpdateSubject(jid, args.slice(0, 100))
        return true
      }
      case 'setdesc': {
        if (!args) { await reply('Use *-setdesc new description*.'); return false }
        await sock.groupUpdateDescription(jid, args.slice(0, 2000))
        await reply('Description updated ✅')
        return true
      }
      case 'panel': {
        const match = args.trim().match(/^(welcome|goodbye|antilink|antispam)\s+(on|off)$/i)
        if (!args.trim()) return sendPanel(sock, jid, message)
        if (!match) {
          await reply('Use *-panel* to view settings, or *-panel welcome on* / *-panel welcome off* (same for goodbye, antilink, and antispam).')
          return false
        }
        const setting = match[1].toLowerCase()
        const value = match[2].toLowerCase() === 'on'
        if ((setting === 'antilink' || setting === 'antispam') && value && !group.botIsAdmin) {
          await reply(`Yuki needs group admin first to enforce ${setting}. I saved the setting, but it won't remove messages until Yuki is an admin.`)
        }
        cfg[setting] = value
        saveSettings()
        await reply(`${setting} is now *${value ? 'on' : 'off'}* ✅`)
        return true
      }
      case 'admins': {
        const admins = meta.participants.filter(p => p.admin).map(p => p.id)
        await reply(`👑 *Admins (${admins.length})*\n${admins.map(id => `• ${tagOf(id)}`).join('\n') || 'None'}`, admins)
        return true
      }
      case 'groupinfo': {
        const admins = meta.participants.filter(p => p.admin).length
        await reply(`*${meta.subject}*\n👥 Members: ${meta.participants.length}\n👑 Admins: ${admins}\n${meta.desc ? `\n${String(meta.desc).slice(0, 500)}` : ''}`)
        return true
      }
      case 'settings': {
        const flag = value => (value ? '✅ on' : '❌ off')
        await reply(`*Yuki group settings*\nWelcome: ${flag(cfg.welcome)}\nGoodbye: ${flag(cfg.goodbye)}\nAnti-link: ${flag(cfg.antilink)}\nAnti-spam: ${flag(cfg.antispam)}\nWarnings before removal: ${cfg.maxWarns}\nYuki is admin: ${group.botIsAdmin ? 'yes' : 'no'}`)
        return true
      }
    }
  } catch (error) {
    console.error(`Group command ${name} failed:`, error.message)
    await reply('WhatsApp refused that. Please check that Yuki is a group admin and try again.')
    return false
  }
  return false
}

// ---- messages ----------------------------------------------------------------
function pickMessage(key, choices) {
  const previous = previousMessageIndex.get(key)
  const available = choices.map((_, index) => index).filter(index => index !== previous)
  const index = available[Math.floor(Math.random() * available.length)]
  previousMessageIndex.set(key, index)
  return choices[index]
}

const LINK_MENU_MESSAGES = [
  `What should Yuki do with this link?\nReply with a start second for a sticker, send *-d* to download the video, *-song* for audio, or *cancel*.`,
  `Got your link. Reply with a number for the sticker start time (*0* = beginning), *-d* for the video, *-song* for audio, or *cancel*.`
]

// Menu style: plain WhatsApp formatting. Bold headings, commands in `code` (tap to copy), one short line each.
const fxLight = text => String(text)
const fxBold = text => String(text)
const sc = fxLight
const menuTitle = (left, right) => `*${left.toUpperCase()} ${right.toUpperCase()}*`
const menuHead = text => `*${text.charAt(0).toUpperCase() + text.slice(1)}*`
const menuRow = (command, text) => `• \`${command}\` – ${text}`
const MENU_LINE = ''
const menuFoot = () => '_made by Kitty_'

const helpSection = (title, rows) => [menuHead(title), ...rows.map(([command, text]) => menuRow(command, text))].join('\n')
const HELP_TEXT = [
  menuTitle('yuki', 'menu'),
  '_Every command starts with -_',
  '',
  helpSection('media', [
    ['-s', 'sticker maker'],
    ['-take', 'copy a sticker'],
    ['-toimg', 'sticker to photo'],
    ['-d <link>', 'download video'],
    ['-d <name>', 'download song'],
    ['-song <name or link>', 'audio only'],
    ['-clip <link> 1:20 1:45', 'cut a video'],
    ['-tomp3', 'video to audio'],
    ['-fx <effect>', 'voice and video effects'],
    ['.sfx <name>', 'meme sounds']
  ]),
  '',
  helpSection('search', [
    ['-yt <words>', 'youtube results'],
    ['-get pic <word>', 'pictures'],
    ['-p <word>', 'picture stickers'],
    ['-p video <word>', 'video stickers'],
    ['-anime', 'find anime from a screenshot'],
    ['-shazam', 'find a song from audio'],
    ['-lyrics <song>', 'song details and lyric links']
  ]),
  '',
  helpSection('smart', [
    ['yuki <question>', 'chat with AI'],
    ['-see', 'AI reads a picture, text and all'],
    ['-hear', 'voice note to text'],
    ['-imagine <idea>', 'AI image from words'],
    ['-summary', 'catch up on a group chat (admins)'],
    ['-tr <lang>', 'translate a message'],
    ['-tts <text>', 'text to voice'],
    ['-wiki <topic>', 'wikipedia summary'],
    ['-define <word>', 'dictionary'],
    ['-calc <math>', 'calculator'],
    ['-graph x^2 - 4', 'plot any formula'],
    ['-currency 100 usd lkr', 'convert money'],
    ['-weather <city>', 'weather now'],
    ['-ss <site>', 'website screenshot'],
    ['-qr <text>', 'make a QR code']
  ]),
  '',
  helpSection('ranks', [
    ['-rank', 'your rank card'],
    ['-top', 'most active members'],
    ['-ranks', 'all tiers, Bronze to Grandmaster']
  ]),
  '',
  helpSection('group', [
    ['-poll Q | A | B', 'make a poll'],
    ['-giveaway 2 prize', 'pick winners (admins)'],
    ['-inactive', 'silent members (admins)'],
    ['-afk <reason>', 'tell people you are away'],
    ['-remind 10m text', 'reminder'],
    ['-pp @user', 'profile photo']
  ]),
  '',
  helpSection('games', [
    ['-ttt', 'tic tac toe'],
    ['-hangman', 'guess the word'],
    ['-trivia', 'quiz'],
    ['-emoji', 'guess from emojis'],
    ['-math', 'math race']
  ]),
  '',
  helpSection('create', [
    ['-brat <text>', 'green brat sticker'],
    ['-meme top | bottom', 'meme on a picture']
  ]),
  '',
  helpSection('more', [
    ['-vv  /  -vv2', 'open view-once'],
    ['-ping', 'speed'],
    ['-info', 'about Yuki'],
    ['-owner', 'owner contact'],
    ['-help admin', 'admin menu']
  ]),
  '',
  menuFoot()
].join('\n')

const GROUP_HELP_MENU_TEXT = HELP_TEXT

const ADMIN_HELP_TEXT = [
  menuTitle('yuki', 'admin'),
  MENU_LINE,
  `_${sc('group admins only. some commands also need yuki to be a group admin.')}_`,
  '',
  menuHead('members'),
  menuRow('-kick @user', 'remove someone'),
  menuRow('-add 94771234567', 'add a number'),
  menuRow('-promote @user', 'make admin'),
  menuRow('-demote @user', 'remove admin'),
  menuRow('-warn @user reason', 'give a warning'),
  menuRow('-unwarn @user', 'remove a warning'),
  menuRow('-warns @user', 'see warnings'),
  '',
  menuHead('messages'),
  menuRow('-del', 'delete a replied message'),
  menuRow('-tagall text', 'tag everyone'),
  menuRow('-hidetag text', 'tag without showing'),
  menuRow('-mute  /  -unmute', 'lock or open the chat'),
  '',
  menuHead('group'),
  menuRow('-link  /  -revoke', 'invite link'),
  menuRow('-setname name', 'change the name'),
  menuRow('-setdesc text', 'change the description'),
  menuRow('-groupinfo', 'group details'),
  menuRow('-admins', 'list the admins'),
  menuRow('-settings', 'yuki settings here'),
  '',
  menuHead('automation'),
  menuRow('-welcome on/off', 'welcome message'),
  menuRow('-goodbye on/off', 'goodbye message'),
  menuRow('-antilink on/off', 'block invite links'),
  menuRow('-antispam on/off', 'stop flooding'),
  menuRow('-panel', 'settings panel'),
  '',
  menuHead('tools'),
  menuRow('-check <number>', 'on whatsapp?'),
  menuRow('-giveaway 2 prize', 'pick random winners'),
  menuRow('-inactive', 'members who never chat'),
  menuRow('-summary', 'catch-up of the chat'),
  '',
  menuHead('owner'),
  menuRow('-addreact ok/fail', 'reaction stickers'),
  menuRow('-autostatus view/react on/off', 'auto status'),
  menuRow('-antidelete on/owner/off', 'show deleted messages'),
  menuRow('-antiedit on/owner/off', 'show edited messages'),
  menuRow('-st', 'post to status'),
  menuRow('-mode public/private', 'who can use yuki'),
  menuRow('-setinfo', 'video shown by -info'),
  menuRow('-infomode sound/loop', 'info video style'),
  menuRow('-aistatus', 'AI keys and limits'),
  menuRow('-stats', 'uptime, memory, jobs'),
  menuRow('.status', 'CPU and RAM of the bot host'),
  menuRow('.offline / .online', 'hide yuki’s online and typing'),
  menuRow('-groups', 'list yuki’s groups'),
  menuRow('-bc text', 'message all groups'),
  menuRow('-join link / -leave', 'join or leave a group'),
  menuRow('-block / -unblock', 'block a number'),
  menuRow('-setbio / -setpp', 'change yuki’s bio or photo')
].join('\n')

async function fitHelpImage(buffer) {
  let folder
  try {
    folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-help-'))
    const input = path.join(folder, 'source-image')
    const output = path.join(folder, 'help-image.jpg')
    await writeFile(input, buffer)
    const filter = [
      'split[bg][fg]',
      '[bg]scale=960:540:force_original_aspect_ratio=increase,crop=960:540,boxblur=18:8[blur]',
      '[fg]scale=960:540:force_original_aspect_ratio=decrease[subject]',
      '[blur][subject]overlay=(W-w)/2:(H-h)/2,setsar=1'
    ].join(';')
    await run(ffmpegPath || 'ffmpeg', ['-y', '-i', input, '-filter_complex', filter, '-frames:v', '1', '-q:v', '5', output], { timeoutMs: 20_000 })
    return await readFile(output)
  } catch (error) {
    console.warn('Could not resize Yuki help image:', error.message)
    return buffer
  } finally {
    if (folder) await rm(folder, { recursive: true, force: true })
  }
}

function refreshPinterestHelpSources() {
  if (pinterestHelpRefresh) return pinterestHelpRefresh
  pinterestHelpRefresh = (async () => {
    try {
      // Different searches each refresh, and the pictures pile up in one pool, so the menu keeps changing.
      const queries = [
        'Hatsune Miku desktop wallpaper', 'Hatsune Miku wallpaper 4k', 'Miku Vocaloid wallpaper landscape',
        'Hatsune Miku anime wallpaper pc', 'Miku aesthetic wallpaper horizontal', 'Hatsune Miku fanart wide',
        'Miku cyber wallpaper desktop', 'Hatsune Miku scenery wallpaper'
      ]
      const picked = [...queries].sort(() => Math.random() - 0.5).slice(0, 2)
      const unique = new Map(pinterestHelpSources.items.map(item => [item.url, item]))
      const add = pins => {
        for (const pin of pins.filter(isPinImage)) {
          if (pin.imageUrl && !unique.has(pin.imageUrl)) unique.set(pin.imageUrl, { id: `url:${pin.imageUrl}`, url: pin.imageUrl })
        }
      }
      // both searches run at the same time
      await Promise.all(picked.map(async query => {
        try { add(await Promise.race([scrape(query, { max: 20, videos: false, log: () => {} }), new Promise((_, reject) => setTimeout(() => reject(new Error('timed out')), 10_000))])) }
        catch (error) { console.warn(`Pinterest search "${query}" failed:`, error.message) }
      }))
      if (!unique.size) {
        try { add(await scrape('Hatsune Miku desktop wallpaper', { max: 15, videos: false, log: () => {} })) }
        catch (error) { console.warn('Pinterest fallback search failed:', error.message) }
      }
      pinterestHelpSources = { at: Date.now(), items: [...unique.values()].slice(-150) }
    } catch (error) {
      console.warn('Pinterest Mika preview unavailable:', error.message)
      pinterestHelpSources = { ...pinterestHelpSources, at: Date.now() }
    }
    return pinterestHelpSources.items
  })().finally(() => { pinterestHelpRefresh = null })
  return pinterestHelpRefresh
}

// Returns right away when pictures are known (a stale pool refreshes in the background).
// Only the very first call, with nothing known yet, waits (at most 6 seconds).
async function getPinterestHelpSources() {
  const items = pinterestHelpSources.items
  const ttl = items.length >= 20 ? 10 * 60_000 : 60_000
  const stale = Date.now() - pinterestHelpSources.at >= ttl
  if (items.length) {
    if (stale) void refreshPinterestHelpSources()
    return items
  }
  if (!stale) return items
  await Promise.race([refreshPinterestHelpSources(), new Promise(resolve => setTimeout(resolve, 6000))])
  return pinterestHelpSources.items
}

async function getHelpImageSources() {
  await mkdir(HELP_IMAGE_DIR, { recursive: true }).catch(() => {})
  const [remoteSources, names] = await Promise.all([
    getPinterestHelpSources(),
    readdir(HELP_IMAGE_DIR).catch(() => [])
  ])
  const localSources = []
  for (const name of names.filter(file => /\.(?:jpe?g|png|webp|bmp)$/i.test(file))) {
    const file = path.join(HELP_IMAGE_DIR, name)
    try {
      const info = await stat(file)
      localSources.push({ id: `local:${file}:${info.mtimeMs}:${info.size}`, file })
    } catch {}
  }
  const builtInSources = HELP_IMAGES_BASE64.map((data, index) => ({ id: `base64:${index}`, data }))
  const all = [...localSources, ...remoteSources, ...builtInSources]
  return [...new Map(all.map(source => [source.id, source])).values()]
}

async function loadHelpImage(source) {
  if (helpImageBufferCache.has(source.id)) return helpImageBufferCache.get(source.id)
  if (helpImageLoadPromises.has(source.id)) return helpImageLoadPromises.get(source.id)
  const loading = (async () => {
    const original = source.file
      ? await readFile(source.file)
      : source.url
        ? await downloadBuffer(source.url)
        : Buffer.from(source.data, 'base64')
    const fitted = await fitHelpImage(original)
    helpImageBufferCache.set(source.id, fitted)
    while (helpImageBufferCache.size > 32) helpImageBufferCache.delete(helpImageBufferCache.keys().next().value)
    return fitted
  })()
  helpImageLoadPromises.set(source.id, loading)
  try { return await loading }
  finally { helpImageLoadPromises.delete(source.id) }
}

// Keeps a few Miku pictures downloaded and resized in memory, so -help and -owner never wait for them.
let helpTopUpRunning = false
async function topUpHelpImages(target = 6) {
  if (helpTopUpRunning) return
  helpTopUpRunning = true
  try {
    const sources = await getHelpImageSources()
    const isFresh = source => !recentHelpImageIds.includes(source.id)
    const ready = () => sources.filter(source => helpImageBufferCache.has(source.id) && isFresh(source)).length
    const todo = sources.filter(source => !helpImageBufferCache.has(source.id) && isFresh(source)).sort(() => Math.random() - 0.5)
    for (const source of todo.slice(0, 10)) {
      if (ready() >= target) break
      try { await loadHelpImage(source) }
      catch (error) { console.warn('Help image preload skipped:', error.message) }
    }
  } catch (error) {
    console.warn('Help image preload failed:', error.message)
  } finally {
    helpTopUpRunning = false
  }
}

async function chooseHelpImage() {
  const sources = await getHelpImageSources()
  if (!sources.length) return null
  const free = sources.filter(source => !reservedHelpImageIds.has(source.id))
  const cached = free.filter(source => helpImageBufferCache.has(source.id))
  const pickRandom = list => list[Math.floor(Math.random() * list.length)]
  const take = source => {
    reservedHelpImageIds.add(source.id)
    void topUpHelpImages()
    return { id: source.id, image: helpImageBufferCache.get(source.id), url: source.url ?? null }
  }
  // 1) a picture that is already prepared and not shown recently: instant
  const freshCached = cached.filter(source => !recentHelpImageIds.includes(source.id))
  if (freshCached.length) return take(pickRandom(freshCached))
  // 2) nothing prepared: load up to 3 at the same time and use whichever finishes first (max 8 seconds)
  const fresh = free.filter(source => !recentHelpImageIds.includes(source.id) && !helpImageBufferCache.has(source.id))
  const batch = (fresh.length ? fresh : free).sort(() => Math.random() - 0.5).slice(0, 3)
  const loaded = await Promise.race([
    Promise.any(batch.map(async source => { await loadHelpImage(source); return source })).catch(() => null),
    new Promise(resolve => setTimeout(() => resolve(null), 8000))
  ])
  if (loaded) return take(loaded)
  // 3) too slow right now: reuse any prepared picture
  if (cached.length) return take(pickRandom(cached))
  void topUpHelpImages()
  return null
}

// ---- help preview videos (local files in ./help_images + Pinterest videos) ----
const HELP_VIDEO_RE = /\.(?:mp4|mov|mkv|webm|gif)$/i
const helpVideoCache = new Map() // id -> Buffer (small silent mp4)
const helpVideoLoads = new Map()
let pinterestHelpVideos = { at: 0, items: [] }
let pinterestHelpVideoRefresh = null
let helpVideoWarming = false

async function fitHelpVideo(input) {
  const folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-helpvid-'))
  try {
    const output = path.join(folder, 'help.mp4')
    await run(ffmpegPath || 'ffmpeg', [
      '-y', '-i', input, '-t', '8', '-vf', 'scale=480:-2,fps=24', '-an',
      '-c:v', 'libx264', '-preset', 'veryfast', '-crf', '30', '-pix_fmt', 'yuv420p', '-movflags', '+faststart', output
    ], { timeoutMs: 60_000 })
    if ((await stat(output)).size > 8 * 1024 * 1024) throw new Error('Help video is too large')
    return await readFile(output)
  } finally {
    await rm(folder, { recursive: true, force: true })
  }
}

async function getLocalHelpVideos() {
  const names = await readdir(HELP_IMAGE_DIR).catch(() => [])
  const sources = []
  for (const name of names.filter(file => HELP_VIDEO_RE.test(file))) {
    const file = path.join(HELP_IMAGE_DIR, name)
    try {
      const info = await stat(file)
      sources.push({ id: `localvideo:${file}:${info.mtimeMs}:${info.size}`, file })
    } catch {}
  }
  return sources
}

async function getPinterestHelpVideoSources() {
  if (Date.now() - pinterestHelpVideos.at < 30 * 60_000) return pinterestHelpVideos.items
  if (pinterestHelpVideoRefresh) return pinterestHelpVideoRefresh
  pinterestHelpVideoRefresh = (async () => {
    try {
      const pins = await scrape('Hatsune Miku Vocaloid edit', { max: 12, videos: true, log: () => {} })
      const items = pins
        .filter(pin => pin.isVideo && (pin.url || pin.video?.url))
        .slice(0, 10)
        .map(pin => {
          const url = pin.url || pin.video.url
          return { id: `pinvideo:${url}`, url, alt: pin.video?.url && pin.video.url !== url ? pin.video.url : null }
        })
      pinterestHelpVideos = { at: Date.now(), items }
    } catch (error) {
      console.warn('Pinterest help videos unavailable:', error.message)
      pinterestHelpVideos = { ...pinterestHelpVideos, at: Date.now() }
    }
    return pinterestHelpVideos.items
  })()
  try { return await pinterestHelpVideoRefresh }
  finally { pinterestHelpVideoRefresh = null }
}

async function loadHelpVideo(source) {
  if (helpVideoCache.has(source.id)) return helpVideoCache.get(source.id)
  if (helpVideoLoads.has(source.id)) return helpVideoLoads.get(source.id)
  const loading = (async () => {
    let folder
    try {
      let input = source.file
      if (!input) {
        folder = await mkdtemp(path.join(os.tmpdir(), 'yuki-helpdl-'))
        try { input = await downloadSocialVideo(source.url, folder) }
        catch (error) {
          if (!source.alt) throw error
          input = await downloadSocialVideo(source.alt, folder)
        }
      }
      const buffer = await fitHelpVideo(input)
      helpVideoCache.set(source.id, buffer)
      while (helpVideoCache.size > 8) helpVideoCache.delete(helpVideoCache.keys().next().value)
      return buffer
    } finally {
      if (folder) await rm(folder, { recursive: true, force: true })
    }
  })()
  helpVideoLoads.set(source.id, loading)
  try { return await loading }
  finally { helpVideoLoads.delete(source.id) }
}

// Downloads a couple of Pinterest videos in the background so -help never waits for them.
async function prewarmHelpVideos() {
  if (helpVideoWarming) return
  helpVideoWarming = true
  try {
    const remote = await getPinterestHelpVideoSources()
    let warmed = 0
    for (const source of remote) {
      if (helpVideoCache.size >= 6 || warmed >= 2) break
      if (helpVideoCache.has(source.id)) continue
      try {
        await limited(() => loadHelpVideo(source))
        warmed++
      } catch (error) {
        console.warn('Help video prewarm skipped:', error.message)
      }
    }
  } catch (error) {
    console.warn('Help video prewarm failed:', error.message)
  } finally {
    helpVideoWarming = false
  }
}

async function chooseHelpVideo() {
  const locals = await getLocalHelpVideos()
  const ready = [...locals, ...pinterestHelpVideos.items.filter(source => helpVideoCache.has(source.id))]
    .filter(source => !reservedHelpImageIds.has(source.id))
  if (!ready.length) return null
  const fresh = ready.filter(source => !recentHelpImageIds.includes(source.id))
  const pool = fresh.length ? fresh : ready
  const source = pool[Math.floor(Math.random() * pool.length)]
  reservedHelpImageIds.add(source.id)
  try { return { id: source.id, video: await loadHelpVideo(source) } }
  catch (error) {
    reservedHelpImageIds.delete(source.id)
    console.warn('Help video skipped:', error.message)
    return null
  }
}

// Sends the help menu with a random picture OR a short looping video as the preview.
// The help menu is a text message with a link-preview card (picture taken from the website's og:image).
// Everyone in the chat can see this: a normal picture message, then the menu as a normal text message.
// (The old fake "status/contact" quote and the ad-style preview card were not shown to other people.)
async function sendHelp(sock, jid, message, menuText = HELP_TEXT) {
  let selected
  try {
    selected = await chooseHelpImage() // random Miku picture (Pinterest / local)
    const picture = selected?.image ?? [...helpImageBufferCache.values()].at(-1) ?? (await getCardThumb()) ?? null
    if (!picture) console.warn('No picture available for -help (Pinterest unreachable). Put pictures in ./help_images to fix this.')
    if (selected) markHelpImageUsed(selected.id)
    // WhatsApp captions are short, so use a concise public menu to keep picture + menu in one message.
    const card = await brandCard(sock)
    // One message: the picture with the menu as its caption (captions allow about 1,000 characters, so the public menu is compact).
    const compactMenu = menuText === HELP_TEXT ? [
      menuTitle('yuki', 'menu'),
      '',
      '*Media*  `-s` `-take` `-toimg` `-d` `-song` `-clip` `-tomp3` `-fx` `.sfx`',
      '*Search*  `-yt` `-get pic` `-p` `-anime` `-shazam` `-lyrics`',
      '*Smart*  `yuki <question>` `-see` `-hear` `-imagine` `-summary` `-tr` `-tts` `-wiki` `-define` `-calc` `-graph` `-currency` `-weather` `-ss` `-qr`',
      '*Ranks*  `-rank` `-top` `-ranks`',
      '*Group*  `-poll` `-giveaway` `-inactive` `-afk` `-remind` `-pp`',
      '*Games*  `-ttt` `-hangman` `-trivia` `-emoji` `-math`',
      '*Create*  `-brat` `-meme`',
      '*More*  `-vv` `-ping` `-info` `-owner` `-help admin`',
      '',
      menuFoot()
    ].join('\n') : menuText
    let sent = false
    if (picture) {
      try {
        await sock.sendMessage(jid, { image: picture, caption: compactMenu.slice(0, 1020) }, { quoted: card })
        sent = true
      } catch (error) { console.warn('Help picture failed, sending text only:', error.message) }
    }
    if (!sent) await sock.sendMessage(jid, { text: menuText }, { quoted: card })
  } catch (error) {
    console.warn('Yuki help picture unavailable:', error.message)
    await sock.sendMessage(jid, { text: menuText }, { quoted: message })
  } finally {
    if (selected) reservedHelpImageIds.delete(selected.id)
  }
  return true
}

// Reacts to the message that triggered a command: ⏳ while working, then ✅ or ❌ (plus a sticker reaction).
// A handler returning 'wait' means "waiting for the user's next message".
// With a scope, one person can only have MAX_JOBS_PER_USER heavy requests running at once.
const userActive = new Map()

async function tracked(sock, message, task, origin = null, scope = null) {
  const jid = message.key?.remoteJid
  if (scope) {
    const active = userActive.get(scope) ?? 0
    if (active >= MAX_JOBS_PER_USER) {
      void react(sock, message, '⏳')
      await sock.sendMessage(jid, { text: `Easy~ you already have ${active} requests running. Wait for one to finish first ✨` }, { quoted: message }).catch(() => {})
      return
    }
    userActive.set(scope, active + 1)
  }
  try {
    const working = react(sock, message, '⏳') // does not delay the command itself
    let result
    try { result = await task() }
    catch (error) {
      console.error('Command error:', error.message)
      if (error.code === 'BUSY') await sock.sendMessage(jid, { text: friendlyDownloadError(error, 'request') }, { quoted: message }).catch(() => {})
      result = false
    }
    await working // keep the reactions in order: ⏳ first, then the result
    if (result === 'wait') return
    const emoji = result === false ? '❌' : '✅'
    await react(sock, message, emoji)
    void sendStickerReaction(sock, message, result === false ? 'fail' : 'ok')
    if (origin && origin.key?.id !== message.key?.id) await react(sock, origin, emoji)
  } finally {
    if (scope) {
      const left = (userActive.get(scope) ?? 1) - 1
      if (left > 0) userActive.set(scope, left)
      else userActive.delete(scope)
    }
  }
}

const STICKER_COMMANDS = new Set(['s', 'sticker'])
const DOWNLOAD_COMMANDS = new Set(['d', 'dl', 'download', 'video'])
const SONG_COMMANDS = new Set(['song', 'play', 'mp3', 'audio'])

async function handleMessage(sock, message, eventType) {
  if (!message?.message) return
  const jid = message.key?.remoteJid
  if (jid === 'status@broadcast') {
    const statusId = message.key?.id
    if (eventType === 'notify' && statusId && !handled.has(statusId)) {
      handled.add(statusId)
      await handleStatusUpdate(sock, message)
    }
    return
  }
  if (!jid || jid.endsWith('@newsletter')) return
  rememberIncoming(message)
  if (message.message.protocolMessage?.type === 0 && message.message.protocolMessage.key) { await handleRevoke(sock, message.message.protocolMessage.key); return }
  if (message.message.protocolMessage?.type === 14 && message.message.protocolMessage.key) { await handleEdit(sock, message.message.protocolMessage.key, message.message.protocolMessage.editedMessage); return }
  if (antiDeleteMode() !== 'off' || antiEditMode() !== 'off') rememberForAntiDelete(message)
  void cacheViewOnce(sock, message)
  const promoted = logGroupMessage(message, sock)
  if (promoted) {
    void (async () => {
      try {
        const image = await makePromoCard(promoted.name, promoted.level, promoted.tier)
        await sock.sendMessage(jid, { image, caption: `${tagOf(promoted.who)} reached *${promoted.tier.name}*!`, mentions: [promoted.who] })
      } catch (error) { console.warn('Promotion card failed:', error.message) }
    })()
  }
  if (jid.endsWith('@s.whatsapp.net') && !message.key?.fromMe) addStatusAudience([jid])
  if (message.key?.fromMe && eventType !== 'notify') return

  // Ignore old history that WhatsApp replays after a reconnect.
  const sentAt = timestampSeconds(message)
  if (sentAt && Date.now() / 1000 - sentAt > OLD_MESSAGE_SECONDS) return

  const id = message.key?.id
  if (id && handled.has(id)) return
  if (id) {
    handled.add(id)
    if (handled.size > 500) handled.delete(handled.values().next().value)
  }

  const text = textOf(message).trim()
  const scope = messageScope(message, jid)
  if (isGroup(jid) && !message.key?.fromMe) await afkWatch(sock, jid, message, text).catch(error => console.warn('AFK watch error:', error.message))

  // Group auto-moderation (anti-link / anti-spam) runs before commands.
  if (isGroup(jid) && !message.key?.fromMe) {
    try { if (await runAutoMod(sock, jid, message, text)) return }
    catch (error) { console.warn('Auto-mod error:', error.message) }
  }

  if (sfxMenus.size && await handleSfxReply(sock, jid, message, text)) return

  // private mode: Yuki only answers the owner
  if ((settings.mode ?? 'public') === 'private' && !isOwner(message, jid)) return

  const pending = getPending(scope)
  const commandText = /^yuki\b/i.test(text) ? text.replace(/^yuki\b\s*[,!?:;.-]?\s*/i, '').trim() : text
  const command = parseCommand(commandText)

  // Follow-up replies for -s flows (link, then start second).
  if (pending) {
    if (/^(cancel|stop)$/i.test(text)) {
      pendingFlows.delete(scope)
      await sock.sendMessage(jid, { text: 'Request cancelled.' }, { quoted: message })
      await react(sock, message, '✅')
      if (pending.origin) await react(sock, pending.origin, '❌')
      return
    }
    if (!command) {
      if (pending.stage === 'link') {
        const url = extractUrls(text)[0]
        if (url) {
          await tracked(sock, message, () => linkToSticker(sock, jid, message, scope, url, parseStart(text.replace(url, '')), pending.origin), pending.origin, scope)
          return
        }
      } else if (pending.stage === 'start') {
        const skip = /^(skip|start|begin|beginning|no)$/i.test(text)
        const secondsMatch = text.match(/^(\d+(?:\.\d+)?)\s*(?:s|sec|secs|seconds?)?$/i)
        if (skip || secondsMatch) {
          const startSecond = skip ? 0 : Number(secondsMatch[1])
          if (startSecond > 600) {
            await sock.sendMessage(jid, { text: 'Send a number from 0 to 600, or say cancel.' }, { quoted: message })
            return
          }
          pendingFlows.delete(scope)
          await tracked(sock, message, () => runLinkSticker(sock, jid, message, pending.url, startSecond), pending.origin, scope)
          return
        }
      }
    } else if (!STICKER_COMMANDS.has(command.name) && !DOWNLOAD_COMMANDS.has(command.name) && !SONG_COMMANDS.has(command.name)) {
      pendingFlows.delete(scope)
    }
  }

  if (/^yuki[.!?~]*$/i.test(text)) {
    await sock.sendMessage(jid, { text: 'Yuki is online. Send a photo or video with -s for a sticker, or -d song name for music. Send -help for the full menu.' }, { quoted: message })
    return
  }

  // "yuki what is ...?" → Yuki answers like a chat bot (only when it is not a command)
  const chatMatch = !command && text.match(/^yuki\b[,!?:;.\s~-]+([\s\S]{2,})$/i)
  if (chatMatch) {
    await tracked(sock, message, () => handleAI(sock, jid, message, chatMatch[1].trim()))
    return
  }

  if (command) {
    const name = command.name
    if (STICKER_COMMANDS.has(name)) {
      await tracked(sock, message, () => handleSticker(sock, jid, message, command.args, scope), null, scope)
      return
    }
    if (DOWNLOAD_COMMANDS.has(name) || SONG_COMMANDS.has(name)) {
      const mode = SONG_COMMANDS.has(name) ? 'audio' : 'auto'
      await tracked(sock, message, () => handleDownload(sock, jid, message, command.args, scope, mode), null, scope)
      return
    }
    if (name === 'help') {
      if (/^admin/i.test(command.args)) {
        await tracked(sock, message, () => handleAdminHelp(sock, jid, message))
      } else if (isGroup(jid)) {
        await tracked(sock, message, () => sendHelp(sock, jid, message, GROUP_HELP_MENU_TEXT))
      } else {
        await tracked(sock, message, () => sendHelp(sock, jid, message))
      }
      return
    }
    if (name === 'menu') {
      await tracked(sock, message, () => sendTapMenu(sock, jid, message))
      return
    }
    if (name === 'take') {
      await tracked(sock, message, () => handleTakeSticker(sock, jid, message))
      return
    }
    if (name === 'anime' || name === 'whatanime') {
      await tracked(sock, message, () => limited(() => handleAnime(sock, jid, message)), null, scope)
      return
    }
    if (name === 'clip' || name === 'cut') {
      await tracked(sock, message, () => handleClip(sock, jid, message, command.args), null, scope)
      return
    }
    if (name === 'shazam' || name === 'findsong') {
      await tracked(sock, message, () => limited(() => handleShazam(sock, jid, message)), null, scope)
      return
    }
    if (name === 'ai' || name === 'ask') {
      await tracked(sock, message, () => handleAI(sock, jid, message, command.args))
      return
    }
    if (name === 'toimg' || name === 'toimage') {
      await tracked(sock, message, () => handleToImage(sock, jid, message))
      return
    }
    if (['game', 'games', 'endgame', 'stopgame', 'trivia', 'emoji', 'math', 'answer', 'ans', 'hangman', 'hang', 'guess', 'ttt', 'tictactoe'].includes(name)) {
      await tracked(sock, message, () => handleGame(sock, jid, message, name, command.args))
      return
    }
    if (name === 'check' || name === 'number') {
      await tracked(sock, message, () => adminOnly(sock, jid, message, () => handleCheck(sock, jid, message, command.args)))
      return
    }
    if (name === 'owner' || name === 'creator' || name === 'dev') {
      await tracked(sock, message, () => handleOwner(sock, jid, message))
      return
    }
    if (name === 'ping') {
      await tracked(sock, message, () => handlePing(sock, jid, message))
      return
    }
    if (STATUS_POST_COMMANDS.has(name)) {
      await tracked(sock, message, () => limited(() => handleStatusUpload(sock, jid, message, command.args)), null, scope)
      return
    }
    if (name === 'autostatus') {
      await tracked(sock, message, () => handleAutoStatusCommand(sock, jid, message, command.args))
      return
    }
    if (EXTRA_COMMANDS.has(name)) {
      await tracked(sock, message, () => handleExtra(sock, jid, message, name, command.args), null, scope)
      return
    }
    if (MORE_COMMANDS.has(name)) {
      await tracked(sock, message, () => handleMore(sock, jid, message, name, command.args), null, scope)
      return
    }
    if (NEW_COMMANDS.has(name)) {
      await tracked(sock, message, () => handleNew(sock, jid, message, name, command.args), null, scope)
      return
    }
    if (OWNER_COMMANDS.has(name)) {
      await tracked(sock, message, () => handleOwnerTool(sock, jid, message, name, command.args))
      return
    }
    if (name === 'offline' || name === 'online') {
      await handleOfflineToggle(sock, jid, message, name)
      return
    }
    if (name === 'vv' || name === 'vv2') {
      await tracked(sock, message, () => handleViewOnce(sock, jid, message, name === 'vv2'))
      return
    }
    if (name === 'antidelete' || name === 'antiedit') {
      await tracked(sock, message, () => handleAntiDelete(sock, jid, message, command.args, name))
      return
    }
    if (name === 'addreact') {
      await tracked(sock, message, () => handleAddReaction(sock, jid, message, command.args))
      return
    }
    if (name === 'sfx' || name === 'sound' || name === 'soundfx') {
      await tracked(sock, message, () => handleSfx(sock, jid, message, command.args))
      return
    }
    if (name === 'get') {
      const match = command.args.match(/^(?:pic|pics|picture|pictures|image|images)\s+([\s\S]+)$/i)
      await tracked(sock, message, async () => {
        if (!match) {
          await sock.sendMessage(jid, { text: 'Use *-get pic cats* to receive five Pinterest pictures.' }, { quoted: message })
          return false
        }
        return handleGetPictures(sock, jid, message, match[1])
      }, null, scope)
      return
    }
    if (name === 'p' || name === 'pinterest') {
      await tracked(sock, message, () => handlePinterest(sock, jid, message, command.args), null, scope)
      return
    }
    if (GROUP_COMMANDS.has(name)) {
      await tracked(sock, message, () => handleGroupCommand(sock, jid, message, command))
      return
    }
    await handleUnknownCommand(sock, jid, message, command)
    return
  }

  const mediaUrl = findSocialVideoUrl(text)
  if (mediaUrl) {
    const allowed = isGroup(jid) ? AUTO_LINK_MENU_IN_GROUPS : AUTO_LINK_MENU_IN_PRIVATE
    if (!allowed) return
    setPending(scope, { stage: 'start', url: mediaUrl, origin: message })
    await sock.sendMessage(jid, { text: pickMessage(`link-menu:${scope}`, LINK_MENU_MESSAGES) }, { quoted: message })
  }
}

async function startYuki() {
  await loadSettings()
  const { state, saveCreds } = await useMultiFileAuthState('./yuki_auth')
  const sock = makeWASocket({
    auth: state,
    logger,
    markOnlineOnConnect: false,
    syncFullHistory: false,
    getMessage: async key => sentStore.get(key.id),
    // Only reuse group info while it is fresh. A stale member list makes WhatsApp skip new members/devices, so they never receive the bot's messages.
    cachedGroupMetadata: async jid => {
      const cached = groupMetaCache.get(jid)
      return cached && Date.now() - cached.at < 60_000 ? cached.data : undefined
    }
  })

  const rawSend = sock.sendMessage.bind(sock)
  sock.sendMessage = async (...args) => {
    const sent = await rawSend(...args)
    rememberSent(sent)
    return sent
  }

  sock.ev.on('creds.update', saveCreds)
  const contactIds = list => (list ?? []).map(contact => contact.phoneNumber ?? contact.id)
  sock.ev.on('contacts.upsert', contacts => addStatusAudience(contactIds(contacts)))
  sock.ev.on('contacts.update', contacts => addStatusAudience(contactIds(contacts)))
  sock.ev.on('messaging-history.set', ({ contacts }) => addStatusAudience(contactIds(contacts)))
  sock.ev.on('connection.update', ({ connection, qr, lastDisconnect }) => {
    if (qr) {
      console.log(`\n${BOT_NAME}: Scan this QR in WhatsApp → Linked devices → Link a device\n`)
      qrcode.generate(qr, { small: true })
    }
    if (connection === 'open') {
      if (settings.offline) startOfflineTimer(sock)
      console.log(`${BOT_NAME} is connected as +${idUser(sock.user?.id)}. Statuses (-st) are posted on this account. Keep this terminal open.`)
      void topUpHelpImages()
      void checkYtDlpHealth()
    }
    if (connection === 'close') {
      stopOfflineTimer()
      const code = lastDisconnect?.error?.output?.statusCode
      if (code === DisconnectReason.loggedOut) {
        console.error('WhatsApp logged out. Remove ./yuki_auth and restart to link again.')
        process.exitCode = 1
      } else {
        console.log('Connection closed; reconnecting…')
        sock.ev.removeAllListeners('messages.upsert')
        sock.ev.removeAllListeners('group-participants.update')
        sock.ev.removeAllListeners('groups.update')
        sock.ev.removeAllListeners('messages.update')
        setTimeout(startYuki, 3000)
      }
    }
  })
  sock.ev.on('messages.upsert', async ({ messages, type }) => {
    if (type !== 'notify' && type !== 'append') return
    await Promise.allSettled(messages.map(message => handleMessage(sock, message, type).catch(error => {
      console.error('Message handler error:', error.message)
    })))
  })
  sock.ev.on('group-participants.update', event => {
    handleGroupParticipants(sock, event).catch(error => console.error('Group event error:', error.message))
  })
  sock.ev.on('messages.update', events => {
    for (const event of events ?? []) {
      const edited = event.update?.message?.editedMessage?.message ?? event.update?.message?.protocolMessage?.editedMessage
      if (edited) handleEdit(sock, event.key, edited).catch(error => console.warn('Anti-edit error:', error.message))
      const stub = event.update?.messageStubType
      if (stub === 1 || (event.update && 'message' in event.update && event.update.message === null)) handleRevoke(sock, event.key).catch(error => console.warn('Anti-delete error:', error.message))
    }
    handlePollUpdates(sock, events).catch(error => console.warn('Poll update error:', error.message))
  })
  sock.ev.on('groups.update', updates => {
    for (const update of updates ?? []) if (update?.id) groupMetaCache.delete(update.id)
  })
}

startYuki().catch(error => {
  console.error('Could not start Yuki:', error.message)
  process.exitCode = 1
})
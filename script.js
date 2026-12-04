/**
 * Main Levels Mod (.lpk / raw levelstring) -> .gmd (GDShare) & .gdlvl (GD 2.209+) converter.
 *
 * Pure zero-dependency ES module (browser & Node.js 18+).
 * Reverses `levelpackcrypt` (YCipher, GroupCipher & decoy filtering) from waboo.mainlevelsmod.
 *
 * Browser usage:
 *   import { convertLpk, convertLevelString, buildZip } from "./mlm-converter.js";
 *
 *   const pack = await convertLpk(await file.arrayBuffer(), { format: "gdlvl" });
 *   // pack.levels[i] -> { name, fileName, gdlvl, gmd, compressedLevelString, plainLevelString, objectCount, decoyCount }
 *   // const zipBytes = buildZip(pack.levels.map(l => ({ name: `${l.fileName}.gdlvl`, data: l.gdlvl })));
 */

export const DEFAULT_KEY = "invalid string position";
export const DEFAULT_ROUNDS = 4;

const MASK64 = 0xffffffffffffffffn;
const SM_GAMMA = 0x9e3779b97f4a7c15n;
const SM_MUL1 = 0xbf58476d1ce4e5b9n;
const SM_MUL2 = 0x94d049bb133111ebn;
const SEED_INIT = 0x243f6a8885a308d3n;
const FEISTEL_CONST = 0xa24baed4963ee407n;

const DECOY_FRACS = ["", ".5", ".25", ".75"];
const POW10 = Array.from({ length: 19 }, (_, i) => 10n ** BigInt(i));

const textEncoder = new TextEncoder();
const textDecoder = new TextDecoder("utf-8");

/* -------------------------------------------------------------------------- */
/*  levelpackcrypt (bit-exact port from waboo.mainlevelsmod.dll)              */
/* -------------------------------------------------------------------------- */

function splitmix64(x) {
  let z = (x + SM_GAMMA) & MASK64;
  z = ((z ^ (z >> 30n)) * SM_MUL1) & MASK64;
  z = ((z ^ (z >> 27n)) * SM_MUL2) & MASK64;
  return (z ^ (z >> 31n)) & MASK64;
}

/**
 * Derives 64-bit cipher seed from key string (exact match to 0x9e960).
 * @param {string} [key=DEFAULT_KEY]
 * @returns {bigint}
 */
export function deriveSeed(key = DEFAULT_KEY) {
  const bytes = textEncoder.encode(key);
  let h = SEED_INIT;
  for (let i = 0; i < bytes.length; i++) {
    h = splitmix64(h ^ (BigInt(bytes[i]) + 1n));
  }
  return h;
}

function hashContext(seed, domain, ctxBytes) {
  if (ctxBytes.length === 0) return splitmix64(0n);
  const base = splitmix64(seed ^ domain);
  let h = base;
  for (let i = 0; i < ctxBytes.length; i++) {
    h = splitmix64(h ^ (BigInt(ctxBytes[i]) + 1n));
  }
  return splitmix64(h ^ base);
}

/**
 * Format-preserving balanced Feistel bijection on [0, range) with cycle walking
 * (exact match to 0xc7590 + 0x9e610).
 */
function feistelTransform(seed, rounds, val, range, ctxBytes, domain, decrypt) {
  if (range <= 1n) return 0n;

  const subseed = hashContext(seed, domain, ctxBytes);

  let bits = 4;
  if (range >= 2n) {
    let b = 0;
    let tmp = range - 1n;
    while (tmp > 0n) {
      tmp >>= 1n;
      b++;
    }
    bits = b >= 5 ? b : 4;
  }
  const halfBits = (bits + (bits & 1)) >> 1;
  const halfShift = BigInt(halfBits);
  const mask = (1n << halfShift) - 1n;

  const roundKeys = new Array(rounds);
  for (let i = 1; i <= rounds; i++) {
    roundKeys[i - 1] = splitmix64(((BigInt(i) * SM_GAMMA) & MASK64) ^ subseed);
  }

  let cur = val;
  while (true) {
    let L = cur >> halfShift;
    let R = cur & mask;

    if (!decrypt) {
      for (let r = 0; r < rounds; r++) {
        const f = splitmix64(((R + FEISTEL_CONST) & MASK64) ^ roundKeys[r]) & mask;
        const newR = L ^ f;
        L = R;
        R = newR;
      }
      cur = (L << halfShift) | R;
    } else {
      for (let r = rounds - 1; r >= 0; r--) {
        const prevR = L;
        const f = splitmix64(((L + FEISTEL_CONST) & MASK64) ^ roundKeys[r]) & mask;
        L = R ^ f;
        R = prevR;
      }
      cur = (L << halfShift) | R;
    }

    if (cur < range) return cur;
  }
}

/**
 * Checks whether an object is a synthetic decoy inserted by levelpackcrypt (0x9ea70).
 * @param {string} xStr
 * @param {string} yStr
 * @param {string} gStr
 * @param {bigint} seed
 * @returns {boolean}
 */
export function isDecoyObject(xStr, yStr, gStr, seed) {
  if (!xStr || !yStr || !gStr) return false;

  const ctx = textEncoder.encode(xStr);
  const s1 = hashContext(seed, 0x7001n, ctx);
  const expectedG = ((s1 % 9999n) + 1n).toString();
  if (gStr !== expectedG) return false;

  const s2 = hashContext(seed, 0x7002n, ctx);
  const s3 = hashContext(seed, 0x7003n, ctx);
  const s4 = hashContext(seed, 0x7004n, ctx);

  const mag = ((s2 % 6000n) + 1000n).toString();
  const neg = (s3 % 5n) === 0n;
  const frac = DECOY_FRACS[Number(s4 & 3n)];
  const expectedY = `${neg ? "-" : ""}${mag}${frac}`;

  return yStr === expectedY;
}

/**
 * Decrypts or encrypts field 3 (Y coordinate, YCipher @ 0x9f5f0).
 * Preserves sign, integer digit count, and fractional part.
 */
export function transformY(yStr, xStr, seed, rounds = DEFAULT_ROUNDS, decrypt = true) {
  if (!yStr) return yStr;

  let sign = "";
  let s = yStr;
  if (s[0] === "-") {
    sign = "-";
    s = s.slice(1);
  }

  const dot = s.indexOf(".");
  const intPart = dot === -1 ? s : s.slice(0, dot);
  const fracPart = dot === -1 ? "" : s.slice(dot);

  if (intPart.length === 0 || intPart.length > 18) return yStr;
  if (intPart.length > 1 && intPart[0] === "0") return yStr;
  for (let i = 0; i < intPart.length; i++) {
    const c = intPart.charCodeAt(i);
    if (c < 48 || c > 57) return yStr;
  }

  const digits = intPart.length;
  const lo = digits === 1 ? 0n : POW10[digits - 1];
  const span = POW10[digits] - lo;
  const v = BigInt(intPart);
  if (v < lo || v >= POW10[digits]) return yStr;

  const ctx = textEncoder.encode(xStr);
  const out = lo + feistelTransform(seed, rounds, v - lo, span, ctx, 0x300n | BigInt(digits), decrypt);
  return `${sign}${out.toString()}${fracPart}`;
}

/**
 * Decrypts or encrypts field 57 (group IDs separated by '.', GroupCipher @ 0x9f2b0).
 */
export function transformGroups(gStr, xStr, seed, rounds = DEFAULT_ROUNDS, decrypt = true) {
  if (!gStr) return gStr;
  const parts = gStr.split(".");
  const ctx = textEncoder.encode(xStr);
  let changed = false;

  for (let i = 0; i < parts.length; i++) {
    const p = parts[i];
    if (!p || p.length > 4) continue;
    let valid = true;
    for (let j = 0; j < p.length; j++) {
      const c = p.charCodeAt(j);
      if (c < 48 || c > 57) {
        valid = false;
        break;
      }
    }
    if (!valid) continue;

    const v = BigInt(p);
    if (v >= 1n && v <= 9999n) {
      const out = 1n + feistelTransform(seed, rounds, v - 1n, 9999n, ctx, 0x3900n, decrypt);
      parts[i] = out.toString();
      changed = true;
    }
  }

  return changed ? parts.join(".") : gStr;
}

/**
 * Decrypts a plain (decompressed) GD level string in-place by object.
 */
export function decryptPlainLevelString(plainText, options = {}) {
  const {
    key = DEFAULT_KEY,
    rounds = DEFAULT_ROUNDS,
    stripDecoys = true,
    decrypt = true
  } = options;

  const seed = deriveSeed(key);
  const parts = plainText.split(";");
  if (parts.length <= 1) {
    return { plainLevelString: plainText, objectCount: 0, decoyCount: 0 };
  }

  const out = [parts[0]];
  let objectCount = 0;
  let decoyCount = 0;

  for (let idx = 1; idx < parts.length; idx++) {
    const obj = parts[idx];
    if (!obj) continue;

    if (!decrypt) {
      out.push(obj);
      objectCount++;
      continue;
    }

    const kv = obj.split(",");
    let xStr = "";
    let yIdx = -1;
    let gIdx = -1;

    for (let i = 0; i + 1 < kv.length; i += 2) {
      const k = kv[i];
      if (k === "2") xStr = kv[i + 1];
      else if (k === "3") yIdx = i + 1;
      else if (k === "57") gIdx = i + 1;
    }

    const yStr = yIdx !== -1 ? kv[yIdx] : "";
    const gStr = gIdx !== -1 ? kv[gIdx] : "";

    if (stripDecoys && isDecoyObject(xStr, yStr, gStr, seed)) {
      decoyCount++;
      continue;
    }

    if (yIdx !== -1 && yStr) {
      kv[yIdx] = transformY(yStr, xStr, seed, rounds, true);
    }
    if (gIdx !== -1 && gStr) {
      kv[gIdx] = transformGroups(gStr, xStr, seed, rounds, true);
    }

    out.push(kv.join(","));
    objectCount++;
  }

  out.push("");
  return {
    plainLevelString: out.join(";"),
    objectCount,
    decoyCount
  };
}

/* -------------------------------------------------------------------------- */
/*  Base64url & Gzip / Deflate (zero-dependency browser + Node 18+)           */
/* -------------------------------------------------------------------------- */

export function base64UrlToBytes(str) {
  const clean = str.trim().replace(/-/g, "+").replace(/_/g, "/");
  const padded = clean + "=".repeat((4 - (clean.length % 4)) % 4);
  if (typeof Buffer !== "undefined") {
    return new Uint8Array(Buffer.from(padded, "base64"));
  }
  const bin = atob(padded);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

export function bytesToBase64Url(bytes) {
  const u8 = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  let b64;
  if (typeof Buffer !== "undefined") {
    b64 = Buffer.from(u8.buffer, u8.byteOffset, u8.byteLength).toString("base64");
  } else {
    let bin = "";
    const CHUNK = 0x8000;
    for (let i = 0; i < u8.length; i += CHUNK) {
      bin += String.fromCharCode.apply(null, u8.subarray(i, i + CHUNK));
    }
    b64 = btoa(bin);
  }
  return b64.replace(/\+/g, "-").replace(/\//g, "_");
}

async function runCompressionStream(bytes, format, mode) {
  const Ctor = mode === "compress" ? CompressionStream : DecompressionStream;
  const stream = new Ctor(format);
  const writer = stream.writable.getWriter();
  const writePromise = writer.write(bytes).then(() => writer.close());
  const reader = stream.readable.getReader();
  const chunks = [];
  let total = 0;

  while (true) {
    const { value, done } = await reader.read();
    if (done) break;
    if (value) {
      chunks.push(value);
      total += value.length;
    }
  }
  await writePromise;

  const merged = new Uint8Array(total);
  let off = 0;
  for (const c of chunks) {
    merged.set(c, off);
    off += c.length;
  }
  return merged;
}

export async function gzipBytes(bytes) {
  return runCompressionStream(bytes, "gzip", "compress");
}

export async function gunzipBytes(bytes) {
  return runCompressionStream(bytes, "gzip", "decompress");
}

export async function inflateRawBytes(bytes) {
  return runCompressionStream(bytes, "deflate-raw", "decompress");
}

export async function decodeLevelStringPayload(rawText) {
  const trimmed = String(rawText ?? "").replace(/^\uFEFF/, "").trim();
  if (trimmed.startsWith("kS") || trimmed.startsWith("kA") || trimmed.includes(";1,")) {
    return trimmed;
  }
  const rawBytes = base64UrlToBytes(trimmed);
  const isGzip = rawBytes.length >= 2 && rawBytes[0] === 0x1f && rawBytes[1] === 0x8b;
  const plainBytes = isGzip
    ? await gunzipBytes(rawBytes)
    : await runCompressionStream(rawBytes, "deflate", "decompress");
  return textDecoder.decode(plainBytes);
}

export async function encodeLevelStringPayload(plainText) {
  const gz = await gzipBytes(textEncoder.encode(plainText));
  return bytesToBase64Url(gz);
}

/* -------------------------------------------------------------------------- */
/*  .gmd (GDShare XML) & .gdlvl (GD 2.209+) builders                          */
/* -------------------------------------------------------------------------- */

function escapeXml(str) {
  return String(str ?? "")
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;");
}

export function sanitizeFileName(name, fallback = "level") {
  const cleaned = String(name ?? "")
    .replace(/[\\/:*?"<>|\u0000-\u001f]+/g, " ")
    .replace(/\s+/g, " ")
    .replace(/^[.\s]+/, "")
    .trim()
    .slice(0, 120);
  return cleaned || fallback;
}

/**
 * Wraps a compressed GD levelstring (`H4sI...`) into GDShare / GD 2.209 XML (.gmd).
 */
export function buildGmdXml({
  compressedLevelString,
  name = "Untitled",
  creator = "Waboo",
  description = "",
  officialSong = null,
  customSongId = null,
  binaryVersion = 45
}) {
  const tags = [
    `<k>kCEK</k><i>4</i>`,
    `<k>k2</k><s>${escapeXml(name)}</s>`
  ];

  if (description) {
    const descB64 = bytesToBase64Url(textEncoder.encode(description));
    tags.push(`<k>k3</k><s>${descB64}</s>`);
  }

  tags.push(`<k>k4</k><s>${escapeXml(compressedLevelString)}</s>`);

  if (creator) {
    tags.push(`<k>k5</k><s>${escapeXml(creator)}</s>`);
  }

  if (Number.isInteger(customSongId) && customSongId > 0) {
    tags.push(`<k>k45</k><i>${customSongId}</i>`);
  } else if (Number.isInteger(officialSong) && officialSong >= 0) {
    tags.push(`<k>k8</k><i>${officialSong}</i>`);
  }

  tags.push(
    `<k>k13</k><t/>`,
    `<k>k21</k><i>2</i>`,
    `<k>k50</k><i>${binaryVersion}</i>`
  );

  return `<d>${tags.join("")}</d>`;
}

/**
 * Converts .gmd XML string to GD 2.209+ .gdlvl text (gzip + base64url).
 */
export async function gmdToGdlvl(gmdXml) {
  const gz = await gzipBytes(textEncoder.encode(gmdXml));
  return bytesToBase64Url(gz);
}

/**
 * Converts GD 2.209+ .gdlvl text back to .gmd XML string.
 */
export async function gdlvlToGmd(gdlvlText) {
  const bytes = await gunzipBytes(base64UrlToBytes(gdlvlText));
  return textDecoder.decode(bytes);
}

/**
 * Converts a single raw levelstring (.txt, encrypted or plain) to .gmd / .gdlvl.
 * @param {string} rawText
 * @param {object} [options]
 * @param {string} [options.name="Untitled"]
 * @param {string} [options.creator="Waboo"]
 * @param {string} [options.description=""]
 * @param {number|null} [options.officialSong=null]
 * @param {number|null} [options.customSongId=null]
 * @param {boolean} [options.decrypt=true]
 * @param {boolean} [options.stripDecoys=true]
 * @param {string} [options.key=DEFAULT_KEY]
 * @param {number} [options.rounds=DEFAULT_ROUNDS]
 * @param {"gmd"|"gdlvl"|"both"} [options.format="both"]
 */
export async function convertLevelString(rawText, options = {}) {
  const {
    name = "Untitled",
    creator = "Waboo",
    description = "",
    officialSong = null,
    customSongId = null,
    decrypt = true,
    stripDecoys = true,
    key = DEFAULT_KEY,
    rounds = DEFAULT_ROUNDS,
    format = "both"
  } = options;

  const rawPlain = await decodeLevelStringPayload(rawText);
  const { plainLevelString, objectCount, decoyCount } = decryptPlainLevelString(rawPlain, {
    key,
    rounds,
    stripDecoys,
    decrypt
  });

  const compressedLevelString = await encodeLevelStringPayload(plainLevelString);
  const gmd = buildGmdXml({
    compressedLevelString,
    name,
    creator,
    description,
    officialSong,
    customSongId
  });
  const gdlvl = format === "gmd" ? null : await gmdToGdlvl(gmd);

  return {
    name,
    fileName: sanitizeFileName(name),
    objectCount,
    decoyCount,
    plainLevelString,
    compressedLevelString,
    gmd: format === "gdlvl" ? null : gmd,
    gdlvl
  };
}

/* -------------------------------------------------------------------------- */
/*  Minimal zero-dependency ZIP reader (.lpk) & writer (batch export)         */
/* -------------------------------------------------------------------------- */

/**
 * Reads a standard ZIP archive (.lpk) with STORED (0) or DEFLATE (8) entries.
 * @param {ArrayBuffer|Uint8Array} input
 * @returns {Promise<Map<string, Uint8Array>>}
 */
export async function readZipEntries(input) {
  const u8 = input instanceof Uint8Array ? input : new Uint8Array(input);
  const view = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);

  let eocd = -1;
  const minOff = Math.max(0, u8.length - 65557);
  for (let i = u8.length - 22; i >= minOff; i--) {
    if (view.getUint32(i, true) === 0x06054b50) {
      eocd = i;
      break;
    }
  }
  if (eocd === -1) throw new Error("Not a valid ZIP/.lpk archive (EOCD not found)");

  const cdCount = view.getUint16(eocd + 10, true);
  let cdOff = view.getUint32(eocd + 16, true);
  const files = new Map();

  for (let i = 0; i < cdCount; i++) {
    if (view.getUint32(cdOff, true) !== 0x02014b50) {
      throw new Error("Corrupted ZIP central directory");
    }
    const method = view.getUint16(cdOff + 10, true);
    const compSize = view.getUint32(cdOff + 20, true);
    const nameLen = view.getUint16(cdOff + 28, true);
    const extraLen = view.getUint16(cdOff + 30, true);
    const commentLen = view.getUint16(cdOff + 32, true);
    const localOff = view.getUint32(cdOff + 42, true);

    const name = textDecoder.decode(u8.subarray(cdOff + 46, cdOff + 46 + nameLen));
    cdOff += 46 + nameLen + extraLen + commentLen;

    if (name.endsWith("/")) continue;

    const lNameLen = view.getUint16(localOff + 26, true);
    const lExtraLen = view.getUint16(localOff + 28, true);
    const dataStart = localOff + 30 + lNameLen + lExtraLen;
    const rawSlice = u8.subarray(dataStart, dataStart + compSize);

    let data;
    if (method === 0) {
      data = rawSlice.slice();
    } else if (method === 8) {
      data = await inflateRawBytes(rawSlice);
    } else {
      throw new Error(`Unsupported ZIP compression method ${method} for ${name}`);
    }
    files.set(name, data);
  }

  return files;
}

/**
 * Unpacks and converts an entire Main Levels Mod `.lpk` pack.
 * @param {ArrayBuffer|Uint8Array} lpkBuffer
 * @param {object} [options]
 */
export async function convertLpk(lpkBuffer, options = {}) {
  const entries = await readZipEntries(lpkBuffer);

  const metaBytes = entries.get("meta.json");
  const configBytes = entries.get("config.json");
  const resBytes = entries.get("resources.json");
  if (!configBytes || !resBytes) {
    throw new Error("Invalid .lpk pack: missing config.json or resources.json");
  }

  const meta = metaBytes ? JSON.parse(textDecoder.decode(metaBytes)) : {};
  const config = JSON.parse(textDecoder.decode(configBytes));
  const resources = JSON.parse(textDecoder.decode(resBytes));

  const resMap = new Map();
  for (const r of resources) {
    resMap.set(r.id, r);
  }

  const levels = [];
  const usedNames = new Set();

  for (let i = 0; i < (config.levels || []).length; i++) {
    const lvl = config.levels[i];
    const res = resMap.get(lvl.levelStringId);
    if (!res) continue;

    const entryPath = `levelstrings/${res.fileName}`;
    const txtBytes = entries.get(entryPath);
    if (!txtBytes) continue;

    const song = lvl.defaultSong || {};
    const officialSong = song.type === "official" ? Number(song.id) : null;
    const customSongId = song.type === "custom" ? Number(song.id) : null;

    const converted = await convertLevelString(textDecoder.decode(txtBytes), {
      ...options,
      name: lvl.levelName || res.fileName.replace(/\.txt$/i, ""),
      creator: options.creator ?? "Waboo",
      description: options.description ?? (meta.name ? `From ${meta.name}` : ""),
      officialSong,
      customSongId
    });

    let unique = converted.fileName;
    let suffix = 2;
    while (usedNames.has(unique.toLowerCase())) {
      unique = `${converted.fileName} (${suffix++})`;
    }
    usedNames.add(unique.toLowerCase());
    converted.fileName = unique;
    converted.sourceFile = res.fileName;
    converted.difficulty = lvl.levelDifficulty ?? null;
    converted.stars = lvl.starCount ?? 0;
    converted.coins = lvl.coinCount ?? 0;
    converted.defaultSong = song;

    levels.push(converted);
  }

  return { meta, config, levels };
}

/* Minimal STORED ZIP builder for batch downloads (zero dependencies) */

const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let i = 0; i < 256; i++) {
    let c = i;
    for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
    t[i] = c >>> 0;
  }
  return t;
})();

function crc32(bytes) {
  let crc = 0xffffffff;
  for (let i = 0; i < bytes.length; i++) {
    crc = CRC_TABLE[(crc ^ bytes[i]) & 0xff] ^ (crc >>> 8);
  }
  return (crc ^ 0xffffffff) >>> 0;
}

/**
 * Packs `{ name, data }[]` into a standard uncompressed ZIP Uint8Array.
 * @param {Array<{name: string, data: string|Uint8Array}>} files
 * @returns {Uint8Array}
 */
export function buildZip(files) {
  const locals = [];
  const centrals = [];
  let offset = 0;

  for (const file of files) {
    const nameBytes = textEncoder.encode(file.name);
    const dataBytes = typeof file.data === "string"
      ? textEncoder.encode(file.data)
      : (file.data instanceof Uint8Array ? file.data : new Uint8Array(file.data));
    const crc = crc32(dataBytes);

    const local = new Uint8Array(30 + nameBytes.length + dataBytes.length);
    const lv = new DataView(local.buffer);
    lv.setUint32(0, 0x04034b50, true);
    lv.setUint16(4, 20, true);
    lv.setUint16(6, 0x0800, true); // UTF-8
    lv.setUint16(8, 0, true); // STORED
    lv.setUint32(14, crc, true);
    lv.setUint32(18, dataBytes.length, true);
    lv.setUint32(22, dataBytes.length, true);
    lv.setUint16(26, nameBytes.length, true);
    local.set(nameBytes, 30);
    local.set(dataBytes, 30 + nameBytes.length);
    locals.push(local);

    const central = new Uint8Array(46 + nameBytes.length);
    const cv = new DataView(central.buffer);
    cv.setUint32(0, 0x02014b50, true);
    cv.setUint16(4, 20, true);
    cv.setUint16(6, 20, true);
    cv.setUint16(8, 0x0800, true);
    cv.setUint16(10, 0, true);
    cv.setUint32(16, crc, true);
    cv.setUint32(20, dataBytes.length, true);
    cv.setUint32(24, dataBytes.length, true);
    cv.setUint16(28, nameBytes.length, true);
    cv.setUint32(42, offset, true);
    central.set(nameBytes, 46);
    centrals.push(central);

    offset += local.length;
  }

  const cdSize = centrals.reduce((s, c) => s + c.length, 0);
  const eocd = new Uint8Array(22);
  const ev = new DataView(eocd.buffer);
  ev.setUint32(0, 0x06054b50, true);
  ev.setUint16(8, files.length, true);
  ev.setUint16(10, files.length, true);
  ev.setUint32(12, cdSize, true);
  ev.setUint32(16, offset, true);

  const out = new Uint8Array(offset + cdSize + 22);
  let pos = 0;
  for (const l of locals) { out.set(l, pos); pos += l.length; }
  for (const c of centrals) { out.set(c, pos); pos += c.length; }
  out.set(eocd, pos);
  return out;
}

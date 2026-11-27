// Lossless PNG squeezer: decode each screenshot to RGBA, try every exact
// representation (palette orders, grey/RGB/RGBA with tRNS keys), screen
// filter choices by real deflate size, then keep the smallest file.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const SIG = [137, 80, 78, 71, 13, 10, 26, 10];
const CH = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

const CRC_T = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(buf, a, b) {
  let c = -1;
  for (let i = a; i < b; i++) c = CRC_T[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function chunk(type, data, out, at) {
  const v = new DataView(out.buffer, out.byteOffset);
  v.setUint32(at, data.length);
  for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
  out.set(data, at + 8);
  v.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
  return at + 12 + data.length;
}

function buildPng(w, h, ct, plte, trns, idat) {
  const ihdr = new Uint8Array(13);
  const v = new DataView(ihdr.buffer);
  v.setUint32(0, w);
  v.setUint32(4, h);
  ihdr[8] = 8;
  ihdr[9] = ct;
  let size = 8 + 25 + 12 + idat.length + 12;
  if (plte) size += 12 + plte.length;
  if (trns) size += 12 + trns.length;
  const out = new Uint8Array(size);
  out.set(SIG, 0);
  let at = 8;
  at = chunk('IHDR', ihdr, out, at);
  if (plte) at = chunk('PLTE', plte, out, at);
  if (trns) at = chunk('tRNS', trns, out, at);
  at = chunk('IDAT', idat, out, at);
  chunk('IEND', new Uint8Array(0), out, at);
  return out;
}

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

function decode(bytes) {
  for (let i = 0; i < 8; i++) if (bytes[i] !== SIG[i]) throw new Error('bad signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let w = 0;
  let h = 0;
  let ct = 6;
  let plte = null;
  let trns = null;
  const parts = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      w = dv.getUint32(0);
      h = dv.getUint32(4);
      ct = data[9];
      if (data[8] !== 8 || data[12] !== 0) throw new Error('unsupported IHDR');
    } else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') parts.push(data);
    else if (type === 'IEND') break;
    at += 12 + len;
  }
  const bpp = CH[ct];
  const stride = w * bpp;
  const raw = inflateSync(parts.length === 1 ? parts[0] : Buffer.concat(parts));
  const smp = new Uint8Array(h * stride);
  for (let y = 0; y < h; y++) {
    const ft = raw[y * (stride + 1)];
    const s0 = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? smp[o + i - bpp] : 0;
      const b = y > 0 ? smp[p + i] : 0;
      const c = y > 0 && i >= bpp ? smp[p + i - bpp] : 0;
      let pred = 0;
      if (ft === 1) pred = a;
      else if (ft === 2) pred = b;
      else if (ft === 3) pred = (a + b) >> 1;
      else if (ft === 4) pred = paeth(a, b, c);
      smp[o + i] = raw[s0 + i] + pred;
    }
  }
  const n = w * h;
  const rgba = new Uint8Array(n * 4);
  if (ct === 6) rgba.set(smp);
  else if (ct === 2) {
    const key = trns ? (trns[1] << 16) | (trns[3] << 8) | trns[5] : -1;
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = smp[s];
      rgba[d + 1] = smp[s + 1];
      rgba[d + 2] = smp[s + 2];
      rgba[d + 3] = ((smp[s] << 16) | (smp[s + 1] << 8) | smp[s + 2]) === key ? 0 : 255;
    }
  } else if (ct === 0) {
    const key = trns ? trns[1] : -1;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = smp[i];
      rgba[d + 3] = smp[i] === key ? 0 : 255;
    }
  } else if (ct === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = smp[s];
      rgba[d + 3] = smp[s + 1];
    }
  } else {
    const entries = plte.length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = smp[i];
      rgba[d] = plte[e * 3];
      rgba[d + 1] = plte[e * 3 + 1];
      rgba[d + 2] = plte[e * 3 + 2];
      rgba[d + 3] = trns && e < trns.length ? trns[e] : 255;
    }
    void entries;
  }
  return { w, h, rgba };
}

function analyse(rgba) {
  const n = rgba.length >> 2;
  const aligned = rgba.byteOffset % 4 === 0 ? rgba : rgba.slice();
  const u32 = new Uint32Array(aligned.buffer, aligned.byteOffset, n);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [...counts.keys()].map((c) => {
      const b = new Uint8Array(Uint32Array.of(c).buffer);
      return { r: b[0], g: b[1], b: b[2], a: b[3], word: c, count: counts.get(c) };
    });
  }
  return { opaque, grey, colours, u32 };
}

function alphaKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesFor(rgba, ct) {
  if (ct === 6) return rgba;
  const n = rgba.length >> 2;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

function paletteForm(u32, colours, byLum) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const tx = x.a === 255 ? 1 : 0;
    const ty = y.a === 255 ? 1 : 0;
    if (tx !== ty) return tx - ty;
    if (tx === 0 && x.a !== y.a) return x.a - y.a;
    if (byLum) return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let nTrans = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) nTrans = i + 1;
  });
  const trns = nTrans === 0 ? null : Uint8Array.from(entries.slice(0, nTrans), (c) => c.a);
  const idx = new Uint8Array(u32.length);
  for (let i = 0; i < u32.length; i++) idx[i] = index.get(u32[i]);
  return { ct: 3, bpp: 1, samples: idx, plte, trns };
}

function filterInto(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev ? prev[i] : 0);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev ? prev[i] : 0)) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev ? prev[i] : 0;
      const c = prev && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

function signedCost(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

function makeRaw(samples, w, h, bpp, choice) {
  const stride = w * bpp;
  const raw = new Uint8Array(h * (stride + 1));
  const trials = [0, 1, 2, 3, 4].map(() => new Uint8Array(stride));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < h; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterInto(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let bestType = 0;
    let bestCost = Infinity;
    const before = raw.subarray(Math.max(0, at - 32768), at);
    for (let t = 0; t < 5; t++) {
      filterInto(t, cur, prev, bpp, trials[t]);
      let cost;
      if (choice === 'brute') {
        const row = new Uint8Array(stride + 1);
        row[0] = t;
        row.set(trials[t], 1);
        cost = deflateSync(row, before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
      } else if (choice === 'minsum') cost = signedCost(trials[t]);
      else {
        stamp++;
        let pairs = 0;
        const row = trials[t];
        for (let i = 1; i < row.length; i++) {
          const pair = (row[i - 1] << 8) | row[i];
          if (seen[pair] !== stamp) {
            seen[pair] = stamp;
            pairs++;
          }
        }
        cost = pairs;
      }
      if (cost < bestCost) {
        bestCost = cost;
        bestType = t;
      }
    }
    raw[at] = bestType;
    raw.set(trials[bestType], at + 1);
  }
  return raw;
}

const SCREEN = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };

function squeeze(rgba, w, h) {
  const { opaque, grey, colours, u32 } = analyse(rgba);
  const forms = [];
  if (colours) {
    forms.push(paletteForm(u32, colours, false));
    forms.push(paletteForm(u32, colours, true));
  }
  const key = opaque ? null : alphaKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  forms.push({ ct, bpp: CH[ct], samples: samplesFor(rgba, ct), plte: null, trns });
  const choices = [0, 1, 2, 3, 4, 'minsum', 'pairs', 'brute'];
  const cands = [];
  for (const form of forms) {
    const extra = (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0);
    for (const choice of choices) {
      const raw = makeRaw(form.samples, w, h, form.bpp, choice);
      const z = deflateSync(raw, SCREEN);
      cands.push({ form, raw, score: z.length + extra });
    }
  }
  cands.sort((a, b) => a.score - b.score);
  let best = null;
  for (const cand of cands.slice(0, 3)) {
    const extra = (cand.form.plte ? 12 + cand.form.plte.length : 0) + (cand.form.trns ? 12 + cand.form.trns.length : 0);
    for (const strategy of [0, 1, 2, 3, 4]) {
      const z = deflateSync(cand.raw, { level: 9, memLevel: 9, strategy });
      const total = z.length + extra;
      if (!best || total < best.total) best = { form: cand.form, idat: new Uint8Array(z), total };
    }
  }
  return buildPng(w, h, best.form.ct, best.form.plte, best.form.trns, best.idat);
}

for (const id of readdirSync(IN).sort()) {
  const img = decode(new Uint8Array(readFileSync(join(IN, id, 'image.png'))));
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'image.png'), squeeze(img.rgba, img.w, img.h));
}

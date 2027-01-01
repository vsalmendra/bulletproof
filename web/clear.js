// Everything at once: downloading all outlines, and clearing all data.
import * as core from './core.js'
import { makeDrive, tokens } from './google.js'
import { outlines } from './outlines.js'
import { aboutOf, findOutlines, readOutline, statusOf } from './sync.js'
import { keys, makeVault, sealBackup } from './vault.js'

/** The outlines as files, with what Google Drive has if there is an approval.
    `here` is the state of the open one. With `sealed`, the outlines that are
    encrypted are encrypted files. `missing` are the outlines that were never
    read from Google Drive, and cannot be read now, and `locked` those that need
    a password first. */
export async function collect(here, sealed = false) {
  for (const a of accounts()) if (tokens.of(a)) await findOutlines(a).catch(e => { if (!e.kind) throw e })
  const files = [], missing = [], locked = [], used = new Set()
  for (const e of outlines.all) {
    const unread = e.folder && !e.make && !statusOf(e.id).at && core.isBlank(here())
    const state = e.id !== outlines.mine ? await readOutline(e.id) : unread ? null : here()
    const about = await aboutOf(e.id), key = about && await keys.find(about.id)
    if (!state) { (about && !key ? locked : missing).push(e); continue }
    const plain = e.name.replace(/[\\/:*?"<>|\u0000-\u001f]/g, '-').replace(/^\.+|[. ]+$/g, '') || 'Outline'
    let name = plain
    for (let n = 2; used.has(name.toLowerCase()); n++) name = `${plain} ${n}`
    used.add(name.toLowerCase())
    files.push(sealed && about ? { name: `${name} (encrypted).json`, text: sealBackup(makeVault(about, key), core.save(state)) } : { name: `${name}.opml`, text: core.save(state) })
  }
  return { files, missing, locked }
}
/** The outlines that are encrypted, and what is stored here about that. `open`
    tells whether this browser can read them now. */
export async function encrypted() {
  const all = await Promise.all(outlines.all.map(async e => {
    const about = await aboutOf(e.id)
    return about && { id: e.id, name: e.name, about, open: !!await keys.find(about.id) }
  }))
  return all.filter(Boolean)
}

export const accounts = () => [...new Set(outlines.all.map(e => e.account).filter(Boolean))]

const table = Uint32Array.from({ length: 256 }, (_, n) => {
  for (let k = 0; k < 8; k++) n = n & 1 ? 0xedb88320 ^ (n >>> 1) : n >>> 1
  return n
})
function crc(data) {
  let c = 0xffffffff
  for (const b of data) c = table[(c ^ b) & 255] ^ (c >>> 8)
  return (c ^ 0xffffffff) >>> 0
}

/** A zip file, without compression. */
export function zip(files, time = new Date()) {
  const text = new TextEncoder(), parts = [], list = []
  const clock = time.getHours() << 11 | time.getMinutes() << 5 | time.getSeconds() >> 1
  const day = Math.max(0, time.getFullYear() - 1980) << 9 | time.getMonth() + 1 << 5 | time.getDate()
  let at = 0
  /** Numbers as bytes: pairs of a size and a value. */
  const bytes = (...pairs) => Uint8Array.from(pairs.flatMap(([size, v]) => Array.from({ length: size }, (_, i) => Math.floor(v / 256 ** i) % 256)))
  for (const f of files) {
    const name = text.encode(f.name), data = text.encode(f.text)
    // Version 2.0, names in UTF-8, stored as it is.
    const about = [[2, 20], [2, 0x800], [2, 0], [2, clock], [2, day], [4, crc(data)], [4, data.length], [4, data.length], [2, name.length], [2, 0]]
    parts.push(bytes([4, 0x04034b50], ...about), name, data)
    list.push(bytes([4, 0x02014b50], [2, 20], ...about, [2, 0], [2, 0], [2, 0], [4, 0], [4, at]), name)
    at += 30 + name.length + data.length
  }
  const size = list.reduce((n, p) => n + p.length, 0)
  return new Blob([...parts, ...list, bytes([4, 0x06054b50], [2, 0], [2, 0], [2, files.length], [2, files.length], [4, size], [4, at], [2, 0])], { type: 'application/zip' })
}

const driveOf = account => makeDrive(() => tokens.of(account))
/** All folders of the app in some accounts, also of outlines that this browser
    does not know. */
export const foldersIn = async list => (await Promise.all(list.map(async account =>
  (await driveOf(account).folders()).map(f => ({ ...f, account }))))).flat()
/** Puts folders in the trash of Google Drive. */
export async function trashAll(folders) {
  for (const f of folders) {
    try { await driveOf(f.account).trash(f.id) } catch (e) { if (e.kind !== 'missing') throw e }
  }
}

/** Removes everything of the user from this browser. The files of the app stay,
    so that it still opens without a connection. */
export async function clearBrowser() {
  const mine = name => /^bulletproof([.-]|$)/.test(name)
  const databases = (await indexedDB.databases?.() ?? []).map(d => d.name).filter(mine)
  const names = new Set([...databases, ...outlines.names()])
  const keys = Object.keys(localStorage).filter(mine)
  // Other tabs start again when the list is empty. What they make then is new
  // and has other names, so it is not removed here.
  outlines.empty()
  for (const key of keys) if (key !== outlines.key) localStorage.removeItem(key)
  for (const key of Object.keys(sessionStorage).filter(mine)) sessionStorage.removeItem(key)
  await Promise.all([...names].map(name => new Promise(yes => {
    const r = indexedDB.deleteDatabase(name)
    r.onsuccess = r.onerror = yes
    r.onblocked = () => setTimeout(yes, 3000)
  })))
}

// Encryption. A random key encrypts an outline. It is only ever stored locked:
// there is a list of locked copies, and each opens with one thing: the password,
// the recovery code or a passkey. A new password makes a new locked copy, and the
// outline stays as it is.
//
// The ciphers are from the noble libraries. They work without waiting, which is
// needed to note the last words while the page is closed.
import { atSide } from './side.js'
import { xchacha20poly1305 } from './noble-ciphers-chacha.js'
import { argon2idAsync } from './noble-hashes-argon2.js'
import { hkdf } from './noble-hashes-hkdf.js'
import { sha256 } from './noble-hashes-sha2.js'
import { _dafny, Base, BigNumber, Vault } from './generated.js'
import { fromDafny, toDafny } from './core.js'

const V = Vault.__default
const NONCE = 24
const HARD = { m: 65536, t: 3, p: 1 } // for passwords: 64 MB of memory
const text = new TextEncoder(), plain = new TextDecoder('utf-8', { fatal: true })
const random = n => crypto.getRandomValues(new Uint8Array(n))

export function toBase64(bytes) {
  const parts = []
  for (let i = 0; i < bytes.length; i += 0x8000) parts.push(String.fromCharCode(...bytes.subarray(i, i + 0x8000)))
  return btoa(parts.join(''))
}
export const fromBase64 = s => Uint8Array.from(atob(s), c => c.charCodeAt(0))

/** Encrypts bytes. `place` says what they are, and they only open there. */
function shut(key, place, bytes) {
  const nonce = random(NONCE), box = xchacha20poly1305(key, nonce, text.encode(place)).encrypt(bytes)
  const all = new Uint8Array(NONCE + box.length)
  all.set(nonce)
  all.set(box, NONCE)
  return all
}
/** Throws if the key or the place is another one, or if anything was changed. */
const reopen = (key, place, all) => xchacha20poly1305(key, all.subarray(0, NONCE), text.encode(place)).decrypt(all.subarray(NONCE))

// ----- Locked copies of the key -----

const LETTERS = '0123456789ABCDEFGHJKMNPQRSTVWXYZ' // none that look alike
/** 160 random bits, in groups of 4 characters. */
export function newCode() {
  return Array.from(random(32), b => LETTERS[b & 31]).join('').replace(/.{4}(?=.)/g, '$&-')
}
/** A recovery code as it was typed, or null if it cannot be one. */
function readCode(s) {
  const c = s.toUpperCase().replace(/[\s-]/g, '').replace(/O/g, '0').replace(/[IL]/g, '1')
  return c.length === 32 && [...c].every(x => LETTERS.includes(x)) ? c : null
}

async function secretFor(kind, secret, vault, lock) {
  if (kind === 'passkey') return hkdf(sha256, secret, fromBase64(lock.salt), text.encode(`bulletproof passkey ${vault}`), 32)
  if (kind === 'code') return hkdf(sha256, text.encode(secret), fromBase64(lock.salt), text.encode(`bulletproof code ${vault}`), 32)
  const { m, t, p } = lock
  if (!(m <= 1 << 20 && t <= 20 && p <= 8)) throw new Error('This password would take too long to check')
  return argon2idAsync(text.encode(secret.normalize('NFKC')), fromBase64(lock.salt), { m, t, p, dkLen: 32 })
}
const placeOf = (vault, lock) => `bulletproof lock ${vault} ${lock.kind} ${lock.id}`

/** A copy of the key that opens with `secret`. `kind` is 'password', 'code' or
    'passkey'. `more` is stored with it: for a passkey its id, `cred`, and what to
    call it. */
export async function makeLock(vault, key, kind, secret, more = {}) {
  const lock = { ...more, id: toBase64(random(9)), kind, salt: toBase64(random(16)), ...kind === 'password' ? HARD : {} }
  const wrap = await secretFor(kind, kind === 'code' ? readCode(secret) : secret, vault, lock)
  return { ...lock, box: toBase64(shut(wrap, placeOf(vault, lock), key)) }
}

/** The key, if `secret` is the password or the recovery code, or null. */
export async function openLocks({ id, locks }, secret) {
  const code = readCode(secret)
  for (const lock of locks) {
    if (lock.kind !== 'password' && lock.kind !== 'code') continue // from a newer version
    const s = lock.kind === 'code' ? code : secret
    if (!s) continue
    const wrap = await secretFor(lock.kind, s, id, lock)
    try { return reopen(wrap, placeOf(id, lock), fromBase64(lock.box)) } catch { /* it is not this one */ }
  }
  return null
}

/** The passkeys that open the key. */
export const passkeysOf = about => about.locks.filter(l => l.kind === 'passkey')

/** The key, if the passkey `cred` with this secret opens it, or null. */
export async function openWithPasskey(about, { cred, secret }) {
  for (const lock of passkeysOf(about)) {
    if (lock.cred !== cred) continue
    const wrap = await secretFor('passkey', secret, about.id, lock)
    try { return reopen(wrap, placeOf(about.id, lock), fromBase64(lock.box)) } catch { /* it is not this one */ }
  }
  return null
}

/** Changes to the list of locks. The password and the code always stay in it. */
const change = f => (locks, x) => {
  const plainLock = l => Vault.Lock.create_Lock(toDafny(l.id), toDafny(l.kind), toDafny(l.cred ?? ''))
  const all = new Map([...locks, ...typeof x === 'string' ? [] : [x]].map(l => [l.id, l]))
  const r = f(_dafny.Seq.from(locks.map(plainLock)), typeof x === 'string' ? toDafny(x) : plainLock(x))
  return Array.from(r, l => all.get(fromDafny(l.dtor_id)))
}
export const addPasskey = change(V.AddPasskey)
export const removePasskey = change(V.RemovePasskey)
export const setPassword = change(V.SetPassword)

/** What is stored about the encryption of an outline, for a new key: `id` names
    the key, `n` counts the versions of the list of locks. */
export async function newVault(password, code) {
  const id = toBase64(random(12)).replace(/\W/g, 'x'), key = random(32)
  const locks = [await makeLock(id, key, 'password', password), await makeLock(id, key, 'code', code)]
  return makeVault({ id, n: 1, locks }, key)
}

/** An open vault. `about` is what is stored of it. */
export function makeVault(about, key) {
  return {
    about, key, id: about.id,
    /** Any plain value, encrypted for one place. */
    seal: (place, value) => shut(key, place, text.encode(JSON.stringify(value))),
    open: (place, box) => JSON.parse(plain.decode(reopen(key, place, box))),
  }
}

// ----- The name of an outline, if Google should not see it -----

const placeOfName = id => `bulletproof name ${id}`
export const sealName = ({ id, seal }, name) => toBase64(seal(placeOfName(id), name))
/** The name that is stored with the locked copies of the key, or null. */
export const hiddenName = vault => vault?.about.name ? vault.open(placeOfName(vault.id), fromBase64(vault.about.name)) : null

// ----- Encrypted backups -----

const BACKUP = 'bulletproof backup'
/** An encrypted backup file. It opens with the password or the recovery code of
    this moment. Passkeys stay out, because a file may be kept for longer. */
export const sealBackup = ({ about: { id, locks }, seal }, opml) =>
  JSON.stringify({ format: BACKUP, version: 1, id, locks: locks.filter(l => l.kind === 'password' || l.kind === 'code'), box: toBase64(seal(BACKUP, opml)) })
/** What is in an encrypted backup file, or null if the text is something else. */
export function findSealed(s) {
  if (!/^\s*\{/.test(s)) return null
  try {
    const file = JSON.parse(s)
    return file.format === BACKUP ? file : null
  } catch { return null }
}
/** The readable backup in it. Throws if the file was changed. */
export function openBackup({ id, box }, key) {
  try { return makeVault({ id }, key).open(BACKUP, fromBase64(box)) } catch { throw Object.assign(new Error('The file is damaged.'), { kind: 'damaged' }) }
}

/** 0 for a password that is too weak to use, to 3 for a strong one. */
export const grade = password => V.Grade(toDafny(password)).toNumber()
/** What to do with a folder, by the names of the keys: 'Go', 'Unlock' or 'AskReadable'. */
export const meet = (mine, theirs) => {
  const w = V.Meet(toDafny(mine), toDafny(theirs))
  return w.is_Go ? 'Go' : w.is_Unlock ? 'Unlock' : 'AskReadable'
}
export const isSealed = mine => V.Sealed(toDafny(mine))

// ----- Open keys -----

// The app asks once each time it is opened. The key is in the memory of the page,
// and other tabs get it from there. Only while a page is loaded again, it is in
// `sessionStorage` for a moment.
const KEPT = 'bulletproof.keys'
const MOMENT = 60000
const held = new Map() // name of the key -> the key
const others = 'BroadcastChannel' in globalThis ? new BroadcastChannel(KEPT) : null
others?.unref?.() // so that tests in Node can end
let locking = false

function takeKept() {
  try {
    const { at, keys } = JSON.parse(sessionStorage.getItem(KEPT)) ?? {}
    sessionStorage.removeItem(KEPT)
    if (Math.abs(Date.now() - at) < MOMENT) for (const [id, key] of keys) held.set(id, fromBase64(key))
  } catch { /* it asks again */ }
}
if (!atSide) takeKept() // the page next to it has them

export const keys = {
  hold(id, key) { held.set(id, key) },
  /** The key, if this page has it. */
  of: id => held.get(id) ?? null,
  /** The key, if this page or another tab has it. */
  async find(id) {
    if (held.has(id) || !others) return this.of(id)
    return new Promise(yes => {
      const end = key => { clearTimeout(timer); others.removeEventListener('message', hear); if (key) held.set(id, key); yes(key) }
      const hear = e => { if (e.data.have === id) end(e.data.key) }
      const timer = setTimeout(() => end(null), 200)
      others.addEventListener('message', hear)
      others.postMessage({ want: id })
    })
  },
  /** Forgets all keys, in all tabs. The pages have to be loaded again. */
  lock() {
    locking = true
    held.clear()
    others?.postMessage({ lock: true })
  },
  /** Called when another tab locks. */
  onLock: () => {},
}
others?.addEventListener('message', e => {
  if (e.data.want && held.has(e.data.want)) others.postMessage({ have: e.data.want, key: held.get(e.data.want) })
  if (e.data.lock) { locking = true; keys.onLock() }
})
globalThis.addEventListener?.('pagehide', () => {
  if (locking || !held.size || atSide) return
  try { sessionStorage.setItem(KEPT, JSON.stringify({ at: Date.now(), keys: [...held].map(([id, key]) => [id, toBase64(key)]) })) } catch { /* it asks again */ }
})
globalThis.addEventListener?.('pageshow', e => { if (e.persisted) try { sessionStorage.removeItem(KEPT) } catch { /* there is nothing */ } })

/** What the device that moves an outline to another folder does next: 'Copy',
    'Check', 'Close', 'Announce' or 'Remove'. The numbers are null for never. */
export function nextStep({ read, copied, checked, closed, ready }) {
  const some = n => n === null ? Base.Option.create_None() : Base.Option.create_Some(new BigNumber(n))
  const a = V.Next(Vault.Done.create_Done(new BigNumber(read), some(copied), some(checked), closed, ready))
  return ['Copy', 'Check', 'Close', 'Announce', 'Remove'].find(name => a[`is_${name}`])
}

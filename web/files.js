// The files of the app, kept in the browser so that it opens without a
// connection. The page (update.js) and the service worker (sw.js) use this.
//
// A file is kept under the hash of its content, and `version.json` says which
// file has which hash. It is replaced after all files of the new version are
// there and correct, so a page never gets files of two versions.
const CACHE = 'bulletproof.files'
const CURRENT = 'version.json'

const keyOf = hash => `file/${hash}`
const hex = data => Array.from(new Uint8Array(data), b => b.toString(16).padStart(2, '0')).join('')
export const hashOf = async data => hex(await crypto.subtle.digest('SHA-256', data))

/** The version that is online, or null if that cannot be told now. */
export async function online() {
  try {
    const r = await fetch('version.json', { cache: 'no-store', signal: AbortSignal.timeout(10000) })
    const v = r.ok ? await r.json() : null
    return v?.version && v.files ? v : null
  } catch { return null }
}

const read = async (cache, name) => (await cache.match(name))?.json()

/** The version that is kept, or undefined. */
export const kept = async () => read(await caches.open(CACHE), CURRENT)

/** A file of a version, or undefined. A large file that few people need is
    loaded and kept when it is used for the first time. */
export async function fileOf(v, name) {
  const cache = await caches.open(CACHE)
  if (Object.hasOwn(v.files, name)) return cache.match(keyOf(v.files[name]))
  if (!v.later || !Object.hasOwn(v.later, name)) return undefined
  return await cache.match(keyOf(v.later[name])) ?? await load(cache, name, v.later[name]).then(() => cache.match(keyOf(v.later[name])), () => undefined)
}

async function load(cache, name, hash) {
  const r = await fetch(name, { cache: 'no-cache' })
  const data = await r.arrayBuffer()
  if (!r.ok || await hashOf(data) !== hash) throw new Error(`${name} is not online yet`)
  // GitHub lets browsers use a file for 10 minutes without asking. Then a page
  // of a new version could get a file of the old one, so that is left out.
  const headers = { 'Content-Type': r.headers.get('Content-Type') ?? '', 'Cache-Control': 'no-cache' }
  await cache.put(keyOf(hash), new Response(data, { headers }))
}

/** Keeps all files of a version. Fails, and changes nothing that is in use, if
    some are not online yet. */
export async function keep(v) {
  const cache = await caches.open(CACHE), old = await read(cache, CURRENT)
  if (old?.version === v.version) return
  await Promise.all(Object.entries(v.files).map(async ([name, hash]) => {
    if (!await cache.match(keyOf(hash))) await load(cache, name, hash)
  }))
  await cache.put(CURRENT, Response.json(v))
  // The version before stays too, because a page may still be loading it.
  const needed = new Set([v, old].filter(Boolean).flatMap(x => [...Object.values(x.files), ...Object.values(x.later ?? {})]).map(h => new URL(keyOf(h), location.href).href))
  for (const { url } of await cache.keys()) if (/\/file\/\w+$/.test(url) && !needed.has(url)) await cache.delete(url)
}

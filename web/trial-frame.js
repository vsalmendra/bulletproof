// A trial of the app in a sandbox, see trial.html. The frame belongs to no site,
// so it has no storage and no network. What the app expects of them is replaced
// here with something in memory, before the app starts. Nothing is kept.
if (top === window) location.replace('trial.html')

const put = (o, k, value) => Object.defineProperty(o, k, { value, configurable: true, writable: true })

const texts = () => {
  const all = new Map()
  return new Proxy({
    getItem: k => all.get(k) ?? null, setItem: (k, v) => { all.set(k, String(v)) }, removeItem: k => { all.delete(k) },
  }, { ownKeys: () => [...all.keys()], getOwnPropertyDescriptor: (_, k) => all.has(k) ? { enumerable: true, configurable: true, value: all.get(k) } : undefined })
}
put(window, 'localStorage', texts())
put(window, 'sessionStorage', texts())

// As much of a database as the app uses. Each request is answered a little
// later, and a transaction ends when nothing was asked for after that.
const later = f => setTimeout(f, 0)
const rank = k => Array.isArray(k) ? 2 : typeof k === 'string' ? 1 : 0
/** The order of keys: numbers, texts, then lists by their parts. */
function order(a, b) {
  if (rank(a) !== rank(b)) return rank(a) - rank(b)
  if (rank(a) < 2) return a < b ? -1 : a > b ? 1 : 0
  for (let i = 0; i < a.length && i < b.length; i++) { const o = order(a[i], b[i]); if (o) return o }
  return a.length - b.length
}
class Range {
  constructor(low, high, openLow = false, openHigh = false) { Object.assign(this, { low, high, openLow, openHigh }) }
  has(k) { return (this.low === undefined || order(k, this.low) > (this.openLow ? 0 : -1)) && (this.high === undefined || order(k, this.high) < (this.openHigh ? 0 : 1)) }
  static lowerBound(v, open) { return new Range(v, undefined, open) }
  static upperBound(v, open) { return new Range(undefined, v, false, open) }
  static bound(...all) { return new Range(...all) }
}
const inside = (range, k) => range === undefined || range === null || (range instanceof Range ? range.has(k) : order(range, k) === 0)
class Store {
  constructor(keyPath) { this.keyPath = keyPath; this.all = new Map() } // the key as text -> the key and the value
  find(range) { return [...this.all.values()].filter(([k]) => inside(range, k)).sort(([a], [b]) => order(a, b)) }
}
function open(store, ask) {
  const write = (v, k = v[store.keyPath]) => { store.all.set(JSON.stringify(k), [k, structuredClone(v)]) }
  return {
    get: k => ask(() => structuredClone(store.find(k)[0]?.[1])),
    getAll: range => ask(() => store.find(range).map(([, v]) => structuredClone(v))),
    getAllKeys: range => ask(() => store.find(range).map(([k]) => k)),
    put: (v, k) => ask(() => write(v, k)),
    add: (v, k) => ask(() => { if (store.all.has(JSON.stringify(k ?? v[store.keyPath]))) throw new DOMException('It is there already', 'ConstraintError'); write(v, k) }),
    delete: range => ask(() => { for (const [k] of store.find(range)) store.all.delete(JSON.stringify(k)) }),
    openKeyCursor: (range, way) => ask(() => { const k = store.find(range).at(way === 'prev' ? -1 : 0); return k ? { key: k[0] } : null }),
  }
}
const databases = new Map()
function request(run) {
  const r = { result: undefined, error: null }
  later(() => {
    try { r.result = run(r); r.onsuccess?.({ target: r }) } catch (e) { r.error = e; r.onerror?.({ target: r }) }
  })
  return r
}
function transaction(stores) {
  let waiting = 0
  const t = { error: null, abort() {}, objectStore: name => open(stores.get(name), ask) }
  const rest = () => later(() => later(() => { if (!waiting && !t.ended) { t.ended = true; t.oncomplete?.() } }))
  function ask(run) {
    waiting++
    return request(() => {
      try { return run() } catch (e) { t.error = e; t.ended = true; later(() => t.onabort?.()); throw e } finally { waiting--; rest() }
    })
  }
  rest()
  return t
}
put(window, 'IDBKeyRange', Range)
put(window, 'indexedDB', {
  open: name => request(r => {
    const stores = databases.get(name) ?? new Map()
    r.result = {
      createObjectStore: (n, { keyPath } = {}) => { stores.set(n, new Store(keyPath)) },
      objectStoreNames: { contains: n => stores.has(n) }, transaction: () => transaction(stores), close() {},
    }
    if (!databases.has(name)) { databases.set(name, stores); r.onupgradeneeded?.({ oldVersion: 0, target: r }) }
    return r.result
  }),
  deleteDatabase: name => request(() => { databases.delete(name) }),
  databases: async () => [...databases.keys()].map(name => ({ name })),
})
for (const k of ['serviceWorker', 'locks', 'storage']) put(navigator, k, undefined)
put(window, 'BroadcastChannel', class { postMessage() {} close() {} addEventListener() {} })
// The rules of the page do not cover calls from browser to browser.
for (const k of ['RTCPeerConnection', 'webkitRTCPeerConnection']) delete window[k]

// The app only lets people write when Google Drive was connected.
localStorage.setItem('bulletproof.outlines', JSON.stringify([{ id: '', name: 'Trial', account: 'trial', folder: 'none', main: true }]))
localStorage.setItem('bulletproof.sync', JSON.stringify({ at: 1 }))
localStorage.setItem('bulletproof.later', '1e15')

// ----- What the trial measures -----

const times = []
addEventListener('beforeinput', () => {
  const from = performance.now()
  requestAnimationFrame(() => later(() => {
    times.push(performance.now() - from)
    if (times.length > 15) times.shift()
    parent.postMessage({ typing: [...times].sort((a, b) => a - b)[times.length >> 1] }, '*')
  }))
}, true)
addEventListener('message', e => {
  if (e.source !== parent || !Number.isInteger(e.data?.fill)) return
  document.querySelector('#outline .text')?.focus()
  const d = new DataTransfer()
  d.setData('text/plain', Array.from({ length: Math.min(e.data.fill, 20000) }, (_, i) => `${i % 8 ? '  ' : ''}- Item ${i + 1}`).join('\n'))
  document.activeElement.dispatchEvent(new ClipboardEvent('paste', { clipboardData: d, bubbles: true, cancelable: true }))
  times.length = 0
})

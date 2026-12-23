// Reloads the page when a new version of it is online.
const mine = document.querySelector('meta[name=version]').content
const PLACE = 'bulletproof.place'
const TRIED = 'bulletproof.tried'
const EVERY = 5 * 60000 // between two looks
const QUIET = 60000 // without keys, clicks or scrolling before a reload

const hex = data => Array.from(new Uint8Array(data), b => b.toString(16).padStart(2, '0')).join('')

/** The version that is online, or null if that cannot be told now. */
async function look() {
  try {
    const r = await fetch('version.json', { cache: 'no-store' })
    const v = r.ok ? await r.json() : null
    return v?.version && v.files ? v : null
  } catch { return null }
}

/** Puts all files of a version in the browser's cache, so that the page never
    mixes files of two versions. False if some are not online yet. */
async function get({ files }) {
  try {
    const page = location.pathname.endsWith('/') ? [[location.pathname, files['index.html']]] : []
    const same = await Promise.all([...Object.entries(files), ...page].map(async ([name, want]) => {
      const r = await fetch(name, { cache: 'reload' })
      return r.ok && hex(await crypto.subtle.digest('SHA-256', await r.arrayBuffer())) === want
    }))
    return same.every(Boolean)
  } catch { return false }
}

/** `page.ready()` tells whether a reload would interrupt or lose something, and
    `page.place()` saves everything and describes what is on screen. */
export function watchForUpdates(page) {
  if (!mine) return
  let touched = Date.now(), looked = Date.now(), ready = null, busy = false
  for (const type of ['keydown', 'pointerdown', 'pointermove', 'input', 'wheel', 'scroll', 'paste']) {
    addEventListener(type, () => { touched = Date.now() }, { capture: true, passive: true })
  }
  async function check() {
    if (busy) return
    busy = true
    try {
      if (Date.now() - looked >= EVERY) {
        looked = Date.now()
        const v = await look()
        ready = v && v.version !== mine && v.version !== sessionStorage.getItem(TRIED) && await get(v) ? v.version : null
      }
      if (!ready || Date.now() - touched < QUIET || !page.ready()) return
      const place = await page.place()
      if (!place) return
      sessionStorage.setItem(TRIED, ready)
      sessionStorage.setItem(PLACE, JSON.stringify(place))
      location.reload()
    } catch (e) { console.error(e) } finally { busy = false }
  }
  setInterval(check, 10000)
  document.addEventListener('visibilitychange', () => { if (!document.hidden) check() })
}

/** What was on screen before a reload by this file, or null. */
export function placeBefore() {
  try {
    const place = JSON.parse(sessionStorage.getItem(PLACE))
    sessionStorage.removeItem(PLACE)
    return place
  } catch { return null }
}

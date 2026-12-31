// Reloads the page when a new version of it is online.
import { atSide } from './side.js'
import { hashOf, keep, online } from './files.js'

const mine = document.querySelector('meta[name=version]').content
const PLACE = 'bulletproof.place'
const TRIED = 'bulletproof.tried'
const EVERY = 5 * 60000 // between two looks
const QUIET = 60000 // without keys, clicks or scrolling before a reload

/** Gets all files of a version for the next reload, so that the page never
    mixes files of two versions. False if some are not online yet. */
async function get(v) {
  const { files } = v
  try {
    if (navigator.serviceWorker?.controller) { await keep(v); return true }
    // Without a service worker, the reload takes them from the browser's cache.
    const page = location.pathname.endsWith('/') ? [[location.pathname, files['index.html']]] : []
    const same = await Promise.all([...Object.entries(files), ...page].map(async ([name, want]) => {
      const r = await fetch(name, { cache: 'reload' })
      return r.ok && await hashOf(await r.arrayBuffer()) === want
    }))
    return same.every(Boolean)
  } catch { return false }
}

/** `page.ready()` tells whether a reload would interrupt or lose something, and
    `page.place()` saves everything and describes what is on screen. */
export function watchForUpdates(page) {
  if (!mine || atSide) return
  let touched = Date.now(), looked = Date.now(), ready = null, busy = false
  for (const type of ['keydown', 'pointerdown', 'pointermove', 'input', 'wheel', 'scroll', 'paste', 'used']) {
    addEventListener(type, () => { touched = Date.now() }, { capture: true, passive: true })
  }
  async function check() {
    if (busy) return
    busy = true
    try {
      if (Date.now() - looked >= EVERY) {
        looked = Date.now()
        const v = await online()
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
  if (atSide) return null
  try {
    const place = JSON.parse(sessionStorage.getItem(PLACE))
    sessionStorage.removeItem(PLACE)
    return place
  } catch { return null }
}

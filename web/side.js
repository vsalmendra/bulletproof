// A second place of the outline, next to the first. It is the app once more, in
// a frame, and to the outline it is like one more tab: both have a page and a
// cursor of their own, and take over each other's changes as tabs do.
import { $, el, svg } from './dom.js'

const w = globalThis
/** Whether this page is the one at the side. */
export const atSide = !!w.document && w.top !== w.self && new URLSearchParams(location.search).has('side')
/** What a page keeps for itself is kept apart, because a frame shares the
    storage of its tab. */
export const mineOnly = key => atSide ? `${key}.side` : key
/** Whether there is room for two. */
export const roomy = () => !atSide && matchMedia('(min-width: 901px)').matches

const OPEN = 'bulletproof.beside'
const keep = on => { try { on ? sessionStorage.setItem(OPEN, '1') : sessionStorage.removeItem(OPEN) } catch { /* it closes with the page */ } }

/** The frame, for the page that has it. `show` gets the page at the side to an item. */
export function makeSide() {
  let frame = null
  addEventListener('message', e => {
    if (!frame || e.source !== frame.contentWindow || e.origin !== location.origin) return
    // To the page, what is done at the side counts as being used.
    if (e.data.used) dispatchEvent(new Event('used'))
    if (e.data.close) close()
  })
  function open(ref = '') {
    if (frame) return void frame.contentWindow.postMessage({ show: ref }, location.origin)
    frame = el('iframe', { id: 'side', title: 'Side by side', src: `./?side${ref && `#item=${ref}`}` })
    document.body.append(frame)
    document.body.classList.add('beside')
    keep(true)
  }
  function close() {
    frame?.remove()
    frame = null
    document.body.classList.remove('beside')
    keep(false)
  }
  return {
    open, close,
    get shown() { return !!frame },
    /** Whether the page at the side has the cursor. */
    get used() { return !!frame && document.activeElement === frame },
    /** Opens it again after the page was loaded again. */
    back() { try { if (sessionStorage.getItem(OPEN)) open() } catch { /* it stays closed */ } },
  }
}

/** For the page at the side. */
export function beSide({ show, reading }) {
  document.body.classList.add('atside')
  const tell = m => w.parent.postMessage(m, location.origin)
  let last = 0
  for (const type of ['keydown', 'pointerdown', 'pointermove', 'wheel', 'scroll']) {
    addEventListener(type, () => { if (Date.now() - last > 1000) { last = Date.now(); tell({ used: true }) } }, { capture: true, passive: true })
  }
  addEventListener('message', e => { if (e.source === w.parent && e.origin === location.origin && 'show' in e.data) show(e.data.show) })
  addEventListener('storage', e => { if (e.key === 'bulletproof.reading') reading(e.newValue === 'yes') })
  const close = el('button', { id: 'unside', type: 'button', ariaLabel: 'Close this side', title: 'Close this side', onclick: () => tell({ close: true }) }, svg('M5 5l10 10M15 5 5 15'))
  $('bar').append(close)
}

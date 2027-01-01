// How large the text of the outline is. It is a setting of this browser, because
// a phone and a large screen need different ones.
import { el } from './dom.js'
import { textSize, otherTextSize } from './core.js'

const KEY = 'bulletproof.size'
const stored = () => { try { return Number(localStorage.getItem(KEY)) || 100 } catch { return 100 } }
let size = 100

/** Shows a size. What is being read or written stays where it is on the screen. */
function show(next) {
  if (next === size) return
  const active = document.activeElement?.closest('.row, #title')
  const inView = r => { const b = r.getBoundingClientRect(); return b.bottom > 56 && b.top < innerHeight }
  const still = active && inView(active) ? active : scrollY > 0 ? [...document.querySelectorAll('#outline .row')].find(inView) : null
  const before = still?.getBoundingClientRect().top
  size = next
  document.documentElement.style.setProperty('--size', size / 100)
  dispatchEvent(new Event('textsize'))
  if (still) scrollBy(0, still.getBoundingClientRect().top - before)
}

function set(next) {
  show(next)
  try { next === 100 ? localStorage.removeItem(KEY) : localStorage.setItem(KEY, next) } catch { /* until the page is closed */ }
}
export const larger = () => set(otherTextSize(size, true))
export const smaller = () => set(otherTextSize(size, false))

/** The line of the menu. It stays open, because the right size takes a few tries. */
export function sizeMenu(keys) {
  const now = el('button', { type: 'button', title: 'Back to 100%' })
  const button = (label, name, title, act) => el('button', { type: 'button', textContent: label, ariaLabel: name, title, onclick: () => { act(); tell() } })
  const less = button('−', 'Smaller text', keys[0], smaller), more = button('+', 'Larger text', keys[1], larger)
  const tell = () => {
    now.textContent = `${size}%`
    now.ariaLabel = `Text size ${size}%, back to 100%`
    less.ariaDisabled = String(otherTextSize(size, false) === size)
    more.ariaDisabled = String(otherTextSize(size, true) === size)
  }
  now.onclick = () => { set(100); tell() }
  tell()
  return el('div', { className: 'size', role: 'group', ariaLabel: 'Text size' }, el('span', { textContent: 'Text size' }), less, now, more)
}

show(textSize(stored()))
// Other tabs, and the page at the side.
addEventListener('storage', e => { if (e.key === KEY || e.key === null) show(textSize(stored())) })

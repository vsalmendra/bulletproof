// Suggestions under the cursor while a tag is typed.
import { el, $ } from './dom.js'

export function makeSuggestions() {
  const box = $('suggest')
  let picks = [], chosen = -1, act = null

  function hide() { box.hidden = true; picks = []; chosen = -1 }
  function choose(i) {
    chosen = i
    ;[...box.children].forEach((b, k) => b.setAttribute('aria-selected', k === i))
    box.children[i]?.scrollIntoView({ block: 'nearest' })
  }
  /** Shows a list of { label, detail } at a place. `pick` is called with the one that is picked. */
  function show(list, at, pick, first = -1) {
    if (!list.length) return hide()
    picks = list
    act = pick
    box.replaceChildren(...list.map((x, i) => {
      const b = el('button', { type: 'button', tabIndex: -1, onclick: () => done(i) }, el('span', { textContent: x.label }), x.detail && el('small', { textContent: x.detail }))
      b.setAttribute('role', 'option')
      return b
    }))
    box.hidden = false
    const m = box.getBoundingClientRect()
    box.style.left = `${Math.max(8, Math.min(at.left, innerWidth - m.width - 8))}px`
    box.style.top = `${at.bottom + m.height + 10 > innerHeight ? Math.max(8, at.top - m.height - 4) : at.bottom + 4}px`
    choose(first)
  }
  function done(i) { const x = picks[i], f = act; hide(); f(x) }

  box.addEventListener('mousedown', e => e.preventDefault())
  // Enter picks only after an arrow key, so that it can still end a new tag.
  document.addEventListener('keydown', e => {
    if (box.hidden || e.ctrlKey || e.metaKey || e.altKey) return
    const n = picks.length
    const use = f => { e.preventDefault(); e.stopPropagation(); f() }
    if (e.key === 'ArrowDown') use(() => choose((chosen + 1) % n))
    else if (e.key === 'ArrowUp') use(() => choose((Math.max(chosen, 0) + n - 1) % n))
    else if (e.key === 'Tab' && !e.shiftKey) use(() => done(Math.max(0, chosen)))
    else if (e.key === 'Enter' && !e.shiftKey && chosen >= 0) use(() => done(chosen))
    else if (e.key === 'Escape') use(hide)
  }, true)
  return { show, hide, get open() { return !box.hidden } }
}

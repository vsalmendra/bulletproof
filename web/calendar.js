// The calendar pane: a month, and the items that mention the chosen day.
import * as core from './core.js'
import { command as cmd, timing, fromDafny } from './core.js'
import { $, el } from './dom.js'

const say = (day, options) => new Date(day * 86400000).toLocaleDateString('en-GB', { timeZone: 'UTC', ...options })

export function makeCalendar(page) {
  const box = $('calendar')
  let open = false
  let day = page.today() // the chosen day
  let waiting = 0

  const choose = d => { day = Math.max(0, d); draw() }
  const button = (label, act, name = '') => el('button', { type: 'button', textContent: label, ariaLabel: name || null, onclick: act })

  /** Goes to an item, among the items around it. */
  function show(x) {
    const parent = x.path.at(-1)
    page.run(cmd.zoomTo(x.done && page.shown.hideDone ? x.id : parent?.id ?? null))
    page.run(cmd.setCursor({ id: x.id, field: 'text', pos: 1e9 }), { focus: true })
    page.went()
  }

  function draw() {
    const m = core.monthWith(day), found = core.found(page.state), pages = core.dayPages(page.state), today = page.today()
    const had = box.contains(document.activeElement) && document.activeElement.dataset.day
    const days = Array.from({ length: m.count }, (_, i) => m.first + i).map((d, i) => {
      const n = (found.get(d)?.length ?? 0) + (pages.has(d) ? 1 : 0)
      const b = button(String(i + 1), () => choose(d), `${say(d, { day: 'numeric', month: 'long' })}${n ? `, ${n} ${n === 1 ? 'item' : 'items'}` : ''}`)
      b.className = `${n ? 'has ' : ''}${d === today ? 'today ' : ''}${d === day ? 'chosen' : ''}`
      b.dataset.day = d
      if (d === day) b.setAttribute('aria-current', 'date')
      return b
    })
    if (days[0]) days[0].style.gridColumnStart = m.weekday + 1
    const items = (found.get(day) ?? []).map(id => core.itemOf(page.state, id)).filter(Boolean)
    box.replaceChildren(
      el('div', { className: 'month' }, el('h2', { textContent: say(day, { month: 'long', year: 'numeric' }) }),
        button('Today', () => choose(page.today())),
        button('‹', () => choose(m.first - 1), 'Previous month'), button('›', () => choose(m.first + m.count), 'Next month')),
      el('div', { className: 'grid' }, ...['Mo', 'Tu', 'We', 'Th', 'Fr', 'Sa', 'Su'].map(t => el('span', { textContent: t })), ...days),
      el('section', {}, el('h2', { textContent: say(day, { weekday: 'long', day: 'numeric', month: 'long', year: 'numeric' }) }),
        (pages.has(day) || !page.reading) && el('div', { className: 'buttons' }, button(pages.has(day) ? 'Open the page of this day' : 'Write on this day', () => { page.run(timing.openDay(day), { focus: true }); page.went() })),
        ...items.map(x => el('button', { type: 'button', className: `found${x.done ? ' done' : ''}`, onclick: () => show(x) },
          fromDafny(x.text) || 'Untitled', x.path.length ? el('small', { textContent: x.path.map(p => fromDafny(p.text) || 'Untitled').join(' › ') }) : null)),
        items.length ? null : el('p', { className: 'hint', textContent: 'No items mention this day. Write a date such as 2026-12-15 or 15 Dec 2026 in any item to see it here.' })))
    if (had) box.querySelector(`[data-day="${day}"]`)?.focus()
  }

  return {
    get open() { return open },
    set(value) {
      if (open === value) return
      open = value
      box.hidden = !open
      $('days').setAttribute('aria-expanded', open)
      if (open) { day = core.openDay(page.state) ?? page.today(); draw() }
    },
    /** Draws soon, because finding dates should not hold up typing. */
    later() {
      if (!open) return
      clearTimeout(waiting)
      waiting = setTimeout(() => { if (open) draw() }, 200)
    },
    arrived() { const d = core.openDay(page.state); if (d !== null) day = d },
  }
}

// A window for choosing an item or something else by typing part of its name.
import { $, el } from './dom.js'

/** Opens the window. `list` gives the entries for what is typed, each with
    { label, detail, sign, act }. The first one is chosen until the arrow keys
    choose another. `extra` are buttons at the bottom. */
export function choose(ask, { title, placeholder, list, none, extra = [] }) {
  const input = el('input', { type: 'text', className: 'choose', placeholder, ariaLabel: title, autocomplete: 'off', spellcheck: false })
  const box = el('div', { className: 'choices', id: 'choices' }), hint = el('p', { className: 'hint' })
  for (const [k, v] of [['role', 'combobox'], ['aria-expanded', 'true'], ['aria-controls', 'choices']]) input.setAttribute(k, v)
  box.setAttribute('role', 'listbox')
  let entries = [], at = 0
  const mark = i => {
    at = i
    ;[...box.children].forEach((b, k) => b.setAttribute('aria-selected', k === i))
    box.children[i]?.scrollIntoView({ block: 'nearest' })
  }
  const pick = i => { const x = entries[i]; if (!x) return; $('dialog').close(); x.act() }
  const draw = () => {
    entries = list(input.value.trim())
    box.replaceChildren(...entries.map((x, i) => {
      const b = el('button', { type: 'button', tabIndex: -1, onclick: () => pick(i) }, x.sign ?? null, el('span', { textContent: x.label }), x.detail ? el('small', { textContent: x.detail }) : null)
      b.setAttribute('role', 'option')
      return b
    }))
    hint.hidden = entries.length > 0
    hint.textContent = input.value.trim() ? 'Nothing has all these words.' : none ?? ''
    mark(0)
  }
  input.oninput = draw
  input.onkeydown = e => {
    if (e.isComposing) return
    if (e.key === 'ArrowDown' || e.key === 'ArrowUp') { e.preventDefault(); if (entries.length) mark((at + (e.key === 'ArrowDown' ? 1 : -1) + entries.length) % entries.length) }
    if (e.key === 'Enter') { e.preventDefault(); e.stopPropagation(); pick(at) }
  }
  ask(title, el('div', { className: 'chooser' }, input, box, hint), [...extra, ['Cancel']])
  draw()
  input.focus()
}

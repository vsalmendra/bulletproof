// The bar for formatting that appears over selected text.
import { el, svg, $ } from './dom.js'

const COLOURS = ['yellow', 'green', 'blue', 'purple', 'red', 'orange', 'gray']
const mac = /Mac|iPhone|iPad/.test(navigator.platform)
const keys = (win, onMac) => mac ? onMac : win

/** `page.apply(kind)` gives the selection a style, and `page.has(kind)` tells whether it has it. */
export function makeFormatBar(page) {
  const bar = $('format')
  let last = 'bg-yellow'
  try { last = localStorage.getItem('bulletproof.highlight') ?? last } catch { /* start with yellow */ }
  let open = false // whether the colours are shown

  const button = (label, name, kind, className = '') => {
    const b = el('button', { type: 'button', className, title: name, ariaLabel: name, onclick: () => apply(kind) })
    b.append(label)
    b.dataset.kind = kind
    return b
  }
  function apply(kind) {
    if (kind.startsWith('bg-') && kind !== 'bg-') {
      last = kind
      try { localStorage.setItem('bulletproof.highlight', last) } catch { /* only a preference */ }
    }
    open = false
    if (kind === 'link') page.link()
    else page.apply(kind)
  }
  const swatches = (group, name) => el('div', { className: 'swatches' }, el('span', { textContent: name }),
    ...COLOURS.map(c => button(group === 'fg-' ? 'A' : '', `${name}: ${c}`, group + c, `f-${group}${c}`)),
    button('×', `No ${name.toLowerCase()}`, group))

  function build() {
    const more = el('button', { type: 'button', title: 'Colours', ariaLabel: 'Colours', ariaExpanded: open, onclick: () => { open = !open; build(); place() } }, svg('M5 8l5 5 5-5'))
    bar.replaceChildren(el('div', { className: 'styles' },
      button('B', `Bold (${keys('Ctrl+B', '⌘B')})`, 'b', 'f-b'),
      button('I', `Italic (${keys('Ctrl+I', '⌘I')})`, 'i', 'f-i'),
      button('U', `Underline (${keys('Ctrl+U', '⌘U')})`, 'u', 'f-u'),
      button('S', `Strikethrough (${keys('Ctrl+Shift+X', '⌘⇧X')})`, 's', 'f-s'),
      button(svg('M7 6 3 10l4 4M13 6l4 4-4 4'), `Code (${keys('Ctrl+Shift+C', '⌘⇧C')})`, 'c'),
      button(svg('M8.5 11.5 11.5 8.5M9 6.5l1.8-1.8a3.2 3.2 0 0 1 4.5 4.5L13.5 11M11 13.5l-1.8 1.8a3.2 3.2 0 0 1-4.5-4.5L6.5 9'), `Link (${keys('Ctrl+K', '⌘K')})`, 'link'),
      button(el('span', { className: `f-${last}`, textContent: 'ab' }), `Highlight (${keys('Ctrl+Shift+H', '⌘⇧H')})`, last),
      more, button('×', 'Clear formatting', '')),
    ...(open ? [swatches('bg-', 'Highlight'), swatches('fg-', 'Text colour')] : []))
    for (const b of bar.querySelectorAll('[data-kind]')) {
      const k = b.dataset.kind
      b.setAttribute('aria-pressed', !!k && !k.endsWith('-') && page.has(k))
    }
  }
  function place() {
    const r = page.where()
    if (!r) return hide()
    bar.hidden = false
    const m = bar.getBoundingClientRect(), touch = matchMedia('(pointer: coarse)').matches
    const above = r.top - m.height - 8
    const y = touch || above < 52 ? r.bottom + (touch ? 26 : 8) : above
    bar.style.left = `${Math.max(8, Math.min(r.left + r.width / 2 - m.width / 2, innerWidth - m.width - 8))}px`
    bar.style.top = `${Math.min(y, innerHeight - m.height - 8)}px`
  }
  const hide = () => { bar.hidden = true; open = false }

  // The buttons must not take the selection away.
  bar.addEventListener('mousedown', e => e.preventDefault())
  bar.addEventListener('pointerdown', e => e.stopPropagation())
  return { show() { build(); place() }, hide, get highlight() { return last } }
}

// Code blocks: colours for the code, diagrams that are written in Mermaid, and
// notes that are written in Markdown. They stand in the place of the note while nobody writes in it.
import * as core from './core.js'
import { fromDafny } from './core.js'
import { el } from './dom.js'
import { inked } from './ink.js'

const night = matchMedia('(prefers-color-scheme: dark)')

// ----- Diagrams -----

let frame = null // a promise of the frame that draws
let asked = 0
const answers = new Map()
addEventListener('message', e => {
  if (e.origin === location.origin && e.source !== window && answers.has(e.data?.diagram)) { answers.get(e.data.diagram)(e.data); answers.delete(e.data.diagram) }
})
const start = () => new Promise((yes, no) => {
  const f = el('iframe', { src: 'diagram.html', className: 'drawing', tabIndex: -1, title: 'Diagrams' })
  f.setAttribute('aria-hidden', 'true')
  const late = setTimeout(() => { f.remove(); frame = null; no(new Error('Diagrams cannot be drawn without a connection the first time.')) }, 20000)
  addEventListener('message', function ready(e) {
    if (e.source !== f.contentWindow || e.data?.diagrams !== 'ready') return
    removeEventListener('message', ready)
    clearTimeout(late)
    yes(f)
  })
  document.body.append(f)
})
const drawn = new Map() // the code and the colours -> a promise of an address of the image
function diagram(code) {
  const dark = night.matches, key = `${dark} ${code}`
  if (!drawn.has(key)) {
    if (drawn.size > 60) drawn.clear()
    drawn.set(key, (async () => {
      const f = await (frame ??= start()), id = ++asked
      const { svg, error } = await new Promise(yes => { answers.set(id, yes); f.contentWindow.postMessage({ id, code, dark }, location.origin) })
      if (error) throw new Error(error)
      return URL.createObjectURL(new Blob([svg], { type: 'image/svg+xml' }))
    })())
    drawn.get(key).catch(() => drawn.delete(key))
  }
  return drawn.get(key)
}

// ----- Markdown -----

const colours = (code, lang) => el('pre', {}, ...core.tokens(code, lang).map(t => t.kind ? el('span', { className: `t-${t.kind}`, textContent: t.text }) : t.text))

function part(p) {
  const text = () => inked(p.item)
  if (p.kind === 'h') return el(`h${p.n}`, {}, ...text())
  if (p.kind === 'rule') return el('hr')
  if (p.kind === 'code') return colours(p.note, p.lang.trim().split(/\s+/)[0].toLowerCase())
  if (p.kind === 'table') {
    const line = (cells, tag) => el('tr', {}, ...cells.map(c => el(tag, {}, ...inked(c))))
    const [head, ...rest] = p.table
    return el('div', { className: 'table' }, el('table', {}, el('thead', {}, line(head, 'th')), el('tbody', {}, ...rest.map(r => line(r, 'td')))))
  }
  if (p.kind === 'quote') return el('blockquote', {}, ...text())
  if (p.kind !== 'li' && p.kind !== 'ol') return el('p', { className: p.kind === 'br' ? 'next' : '' }, ...text())
  const mark = p.box ? el('input', { type: 'checkbox', checked: p.done, disabled: true, ariaLabel: 'Done' }) : el('span', { className: 'mark', textContent: p.kind === 'ol' ? `${p.n}.` : '•' })
  return el('div', { className: p.done ? 'entry finished' : 'entry' }, mark, el('div', {}, ...text()))
}
/** The elements for a Markdown text. Each knows where it begins in the text. */
const markdown = code => core.markdown(code).map(p => {
  const e = part(p)
  e.dataset.at = p.at
  if (p.depth || p.kind === 'quote') e.style.setProperty('--deep', p.kind === 'quote' ? p.depth + p.n - 1 : p.depth)
  return e
})
// A long one is cut off in the outline, with a button for all of it.
const sizes = new ResizeObserver(all => { for (const { target } of all) target.parentNode?.classList.toggle('more', target.offsetHeight > 380) })
const isMarkdown = lang => lang === 'markdown' || lang === 'md'

// ----- What is shown -----

/** What a code block is written in: the first word of its text. */
export const langOf = x => (fromDafny(x.text).trim().split(/\s+/)[0] ?? '').toLowerCase()

/** Draws the code of an item, or takes it away if it is no code block. */
export function drawCode(body, x) {
  const code = x.kind === 'code' ? fromDafny(x.note) : '', lang = langOf(x)
  let box = body.querySelector('.shown')
  if (!code.trim()) { box?.remove(); return }
  if (!box) { box = el('div', { className: 'shown' }); body.append(box) }
  box.classList.toggle('drawn', isMarkdown(lang) || lang === 'mermaid')
  box.classList.toggle('paper', isMarkdown(lang))
  const look = `${night.matches} ${lang} ${code}`
  if (box.look === look) return
  box.look = look
  if (isMarkdown(lang)) {
    const sheet = el('div', { className: 'sheet' }, ...markdown(code))
    sizes.observe(sheet)
    return box.replaceChildren(sheet, el('button', { type: 'button', className: 'whole', tabIndex: -1, textContent: 'Show all' }))
  }
  if (lang !== 'mermaid') return box.replaceChildren(colours(code, lang))
  if (!box.firstChild) box.replaceChildren(colours(code, lang))
  // Not after every key.
  clearTimeout(box.wait)
  box.wait = setTimeout(() => diagram(code).then(src => el('img', { src, alt: `Diagram: ${code}` }), e =>
    el('div', {}, colours(code, lang), el('p', { className: 'wrong', textContent: `This diagram cannot be drawn. ${e.message.split('\n')[0]}` })))
    .then(shown => { if (box.look === look) box.replaceChildren(shown) }), 250)
}

// Code blocks: colours for the code, and diagrams that are written in Mermaid.
// Both stand in the place of the note while nobody writes in it.
import * as core from './core.js'
import { fromDafny } from './core.js'
import { el } from './dom.js'

const night = matchMedia('(prefers-color-scheme: dark)')

// ----- Diagrams -----

let frame = null // a promise of the frame that draws
let asked = 0
const answers = new Map()
addEventListener('message', e => {
  if (e.origin === location.origin && answers.has(e.data?.diagram)) { answers.get(e.data.diagram)(e.data); answers.delete(e.data.diagram) }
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
      // An image needs a size of its own.
      const d = new DOMParser().parseFromString(svg, 'image/svg+xml').documentElement, [, , w, h] = d.getAttribute('viewBox').split(/[\s,]+/).map(Number)
      d.setAttribute('width', Math.ceil(w))
      d.setAttribute('height', Math.ceil(h))
      return URL.createObjectURL(new Blob([new XMLSerializer().serializeToString(d)], { type: 'image/svg+xml' }))
    })())
    drawn.get(key).catch(() => drawn.delete(key))
  }
  return drawn.get(key)
}

// ----- What is shown -----

/** Draws the code of an item, or takes it away if it is no code block. */
export function drawCode(body, x) {
  const code = x.kind === 'code' ? fromDafny(x.note) : '', lang = (fromDafny(x.text).trim().split(/\s+/)[0] ?? '').toLowerCase()
  let box = body.querySelector('.shown')
  if (!code.trim()) { box?.remove(); return }
  if (!box) { box = el('div', { className: 'shown' }); body.append(box) }
  const look = `${night.matches} ${lang} ${code}`
  if (box.look === look) return
  box.look = look
  const colours = () => el('pre', {}, ...core.tokens(code, lang).map(t => t.kind ? el('span', { className: `t-${t.kind}`, textContent: t.text }) : t.text))
  if (lang !== 'mermaid') return box.replaceChildren(colours())
  if (!box.firstChild) box.replaceChildren(colours())
  // Not after every key.
  clearTimeout(box.wait)
  box.wait = setTimeout(() => diagram(code).then(src => el('img', { src, alt: `Diagram: ${code}` }), e =>
    el('div', {}, colours(), el('p', { className: 'wrong', textContent: `This diagram cannot be drawn. ${e.message.split('\n')[0]}` })))
    .then(shown => { if (box.look === look) box.replaceChildren(shown) }), 250)
}

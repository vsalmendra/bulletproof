// Texts with their styles, tags and links.
import * as core from './core.js'
import { el } from './dom.js'

export const lookOf = p => [p.tag ? 'tag' : '', p.href ? 'link' : '', ...p.kinds.filter(k => !k.startsWith('a:')).map(k => `f-${k}`)].filter(Boolean).join(' ')

/** One piece of a text, see `core.pieces`. */
export const ink = p => {
  const look = lookOf(p)
  if (!look) return p.text
  const e = el('span', { className: look, textContent: p.text })
  if (p.href) { e.dataset.href = p.href; e.title = p.href }
  return e
}
export const inked = raw => core.pieces(raw).map(ink)

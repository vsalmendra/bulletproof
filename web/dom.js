// Helpers for making page elements.
/** Whether the page is as narrow as a phone. Panes come up from the bottom then. */
export const narrow = () => matchMedia('(max-width: 640px)').matches
export const $ = id => document.getElementById(id)

export const el = (tag, props = {}, ...kids) => {
  const e = Object.assign(document.createElement(tag), props)
  e.append(...kids.filter(k => k !== null && k !== undefined && k !== false))
  return e
}

export const svg = d => {
  const s = document.createElementNS('http://www.w3.org/2000/svg', 'svg')
  s.setAttribute('viewBox', '0 0 20 20')
  s.setAttribute('aria-hidden', 'true')
  const p = document.createElementNS('http://www.w3.org/2000/svg', 'path')
  p.setAttribute('d', d)
  s.append(p)
  return s
}

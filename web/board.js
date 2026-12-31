// The page of an item that is a board: columns next to each other, with cards.
// The rows are the ones of the outline, in another place on the page.
import { el } from './dom.js'

/** Makes the children of a node these ones, and leaves those that stay alone. */
export function fill(parent, nodes) {
  let at = parent.firstChild
  for (const n of nodes) {
    if (n === at) at = at.nextSibling
    else parent.insertBefore(n, at)
  }
  while (at) { const next = at.nextSibling; at.remove(); at = next }
}

const columns = new Map() // by the item that is their heading

/** Puts the rows of a page into columns and cards. `list` has each item with its row. */
export function fillBoard(outline, list, addCard, addColumn) {
  const parts = []
  for (const [x, row] of list) {
    if (!x.level || !parts.length) parts.push({ x, row, cards: [] })
    else {
      const { cards } = parts.at(-1)
      if (x.level === 1 || !cards.length) cards.push([])
      cards.at(-1).push(row)
    }
  }
  fill(outline, [...parts.map(({ x, row, cards }) => {
    let c = columns.get(x.id)
    if (!c) {
      c = el('div', { className: 'column' })
      c.add = el('button', { type: 'button', className: 'addcard', textContent: '+ Add a card', onclick: () => addCard(x.id) })
      columns.set(x.id, c)
    }
    // A card keeps its frame, so that a text one is writing in is not moved.
    fill(c, [row, ...cards.map(rows => {
      const frame = rows[0].frame ??= el('div', { className: 'card' })
      fill(frame, rows)
      return frame
    }), c.add])
    return c
  }), outline.add ??= el('button', { type: 'button', className: 'addcolumn', textContent: '+ Add a column', onclick: addColumn })])
  for (const id of columns.keys()) if (!parts.some(p => p.x.id === id)) columns.delete(id)
}

/**
 * Where something is dropped that is dragged over a board: a place next to a
 * row, or in a column, and the line that shows it. Null if it stays where it is.
 */
export function dropOnBoard(outline, { clientX: x, clientY: y }, moving, isColumn) {
  const box = n => n.getBoundingClientRect(), all = [...outline.querySelectorAll('.column')]
  const column = all.find(c => box(c).right + 6 > x) ?? all.at(-1)
  if (!column) return null
  const head = column.firstChild, c = box(column)
  if (isColumn) {
    if (moving(head)) return null
    const before = x < c.left + c.width / 2
    return { row: head, place: before ? 'Before' : 'Following', left: (before ? c.left - 6 : c.right + 6) - 1, top: c.top, width: 3, height: c.height }
  }
  const cards = [...column.querySelectorAll('.card')], under = cards.find(k => box(k).bottom > y), card = under ?? cards.at(-1)
  if (!card) return { row: head, place: 'Last', left: c.left + 8, top: box(head).bottom + 2, width: c.width - 16, height: 3 }
  if (moving(card.firstChild)) return null
  const k = box(card), before = !!under && y < k.top + k.height / 2
  return { row: card.firstChild, place: before ? 'Before' : 'Following', left: k.left, top: (before ? k.top - 4 : k.bottom + 4) - 1, width: k.width, height: 3 }
}

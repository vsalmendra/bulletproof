// The user interface: draws the state, and turns keys, clicks, the clipboard,
// files and browser storage into commands. What the commands do is decided in
// the Dafny code.
import * as core from './core.js'
import { command as cmd, fromDafny } from './core.js'
import { store } from './store.js'
import { findOutlines, makeSync, newOutline, statusOf, trashOutline } from './sync.js'
import { accounts, clearBrowser, collect, encrypted, foldersIn, trashAll, zip } from './clear.js'
import { forget, outlines } from './outlines.js'
import { getAccess, tokens } from './google.js'
import { askKey, makeLocking } from './lock.js'
import { findSealed, keys as openKeys, makeVault, sealBackup } from './vault.js'
import { makePane } from './pane.js'
import { makeCalendar } from './calendar.js'
import { makeFormatBar } from './format.js'
import { makeSuggestions } from './suggest.js'
import { choose } from './choose.js'
import { releases } from './releases.js'
import { atSide, beSide, makeSide, roomy } from './side.js'
import { larger, smaller, sizeMenu } from './size.js'
import { drawCode } from './code.js'
import { ink, lookOf } from './ink.js'
import { dropOnBoard, fill, fillBoard } from './board.js'
import { makeReminders } from './remind.js'
import { watchForUpdates, placeBefore } from './update.js'
import { canInstall, install } from './install.js'
import { $, el, narrow, svg } from './dom.js'

const mac = /Mac|iPhone|iPad/.test(navigator.platform)
const outline = $('outline')
const titleBox = $('title')
const { version } = releases[0]

// ----- State -----

let state = await store.open(askKey)
/** What the browser's history has for each step: where it was, in which outline. */
const spot = zoom => ({ zoom, outline: outlines.mine })
store.begin(() => state)
let shown = null // the last view that was drawn
const READING = 'bulletproof.reading' // a setting of this browser: look, and change nothing
let reading = localStorage.getItem(READING) === 'yes'
const nameButton = el('button', { type: 'button', className: 'which', title: 'Outlines', onclick: () => $('menu').hidden ? showOutlines() : closeMenu() })
nameButton.setAttribute('aria-haspopup', 'menu')
const rows = new Map() // key of a row, see core.js -> its element

/** Runs a command, then draws the result and places the cursor. */
function run(c, { focus = true, zoomed = false } = {}) {
  if (!drive.status.on) return // it has to be connected first
  const before = core.zoomOf(state)
  state = core.step(state, c)
  const after = core.zoomOf(state)
  if (after !== before && !zoomed) history.pushState(spot(after), '')
  draw()
  if (after !== before) { scrollTo(0, 0); calendar.arrived(); pane.arrived() }
  if (focus) placeCursor()
  store.changed()
}

/** Undo and redo. The log has the steps from before the page was opened, or
    before something else changed the outline. */
function turn(c, name, here) {
  if (!drive.status.on || reading) return
  if (here) return run(c)
  const id = store[name]()
  if (id !== null) run(cmd.setCursor({ id, field: 'text', pos: 1e9 }))
}

/** The items that a command applies to: the selected ones, or the current one. */
function target() {
  const c = shown.cursor
  return !c ? null : 'anchor' in c ? [c.anchor, c.head] : [c.id, c.id]
}

// ----- Drawing -----

function paint(box, x) {
  if (box.shown === x.raw && box.textContent === fromDafny(x.text)) return
  const parts = core.pieces(x.raw).map(p => ({ ...p, look: lookOf(p) }))
  const fits = box.childNodes.length === parts.length && parts.every((p, i) => {
    const n = box.childNodes[i]
    return n.textContent === p.text && (n.nodeType === 3 ? '' : n.className) === p.look && (n.dataset?.href ?? null) === p.href
  })
  if (!fits) {
    const at = document.activeElement === box ? caretIn(box) : null
    box.replaceChildren(...parts.map(ink))
    if (at) setCaret(box, at[1])
  }
  box.shown = x.raw
}

const textBox = label => {
  const t = el('div', { className: 'text', spellcheck: true })
  if (reading) return t
  t.setAttribute('contenteditable', 'plaintext-only')
  if (t.contentEditable !== 'plaintext-only') t.contentEditable = 'true'
  t.setAttribute('role', 'textbox')
  t.setAttribute('aria-label', label)
  return t
}

/** While reading, no text can be typed in, so no keyboard comes up either. */
function setReading(on) {
  syncCursor()
  if (document.activeElement?.closest('#outline, #title')) document.activeElement.blur()
  if (shown.cursor) state = core.step(state, cmd.setCursor(null))
  suggest.hide()
  reading = on
  if (on) localStorage.setItem(READING, 'yes')
  else localStorage.removeItem(READING)
  redraw()
}
/** Draws every row again from nothing. */
function redraw() {
  for (const row of rows.values()) row.remove()
  rows.clear()
  titleBox.replaceChildren()
  delete titleBox.dataset.id
  draw()
}

function drawNote(row, body, item, cursor) {
  const want = item.note.length > 0 || (cursor && cursor.id === item.id && cursor.field === 'note')
  let note = body.querySelector('.note')
  if (!want) { note?.remove(); return }
  if (!note) {
    note = el('textarea', { className: 'note', rows: 1, readOnly: reading })
    note.setAttribute('aria-label', 'Note')
    body.append(note)
    row.fresh = true
  }
  const s = fromDafny(item.note)
  if (note.value !== s) { note.value = s; row.fresh = true }
}

/** What stands before the text: the box of a to-do, or a number. */
function drawLead(row, body, x) {
  let lead = row.querySelector('.lead')
  const want = x.kind === 'todo' ? 'BUTTON' : x.kind === 'number' ? 'SPAN' : ''
  if (lead && lead.tagName !== want) { lead.remove(); lead = null }
  if (!want) return
  if (!lead) {
    lead = want === 'BUTTON' ? el('button', { type: 'button', className: 'lead', tabIndex: -1 }, svg('m5.5 10.5 3 3 6-7')) : el('span', { className: 'lead' })
    if (want === 'BUTTON') lead.setAttribute('role', 'checkbox')
    body.before(lead)
  }
  if (want === 'SPAN') { if (lead.textContent !== `${x.number}.`) lead.textContent = `${x.number}.` }
  else { lead.disabled = reading; lead.ariaLabel = 'Done'; lead.setAttribute('aria-checked', x.done) }
}

const canGrow = CSS.supports('field-sizing', 'content')
function growNotes(list) {
  if (canGrow) return
  const notes = list.map(r => r.querySelector('.note')).filter(Boolean)
  for (const n of notes) n.style.height = 'auto'
  const heights = notes.map(n => n.scrollHeight)
  notes.forEach((n, i) => { n.style.height = heights[i] + 'px' })
}
addEventListener('textsize', () => growNotes([titleBox, ...rows.values()]))

function makeRow(id) {
  const handle = el('div', { className: 'handle', title: 'Click to zoom in, drag to move' })
  const fold = el('button', { className: 'fold', type: 'button', tabIndex: -1 }, svg('M7 3.5 14 10 7 16.5'))
  const dots = el('button', { className: 'dots', type: 'button', tabIndex: -1, ariaLabel: 'Item menu' }, svg('M4 10h.01M10 10h.01M16 10h.01'))
  const row = el('div', { className: 'row' }, dots, fold, handle, el('div', { className: 'body' }, textBox('Item')))
  row.dataset.id = id
  row.setAttribute('role', 'listitem')
  return row
}

// The items that the app itself adds: what they are for, and their icons.
const systemItems = {
  board: ['A board', 'M3.5 4h3.4v12H3.5zM8.3 4h3.4v8H8.3zM13.1 4h3.4v10h-3.4z'],
  calendar: ['The pages of your days', 'M3.5 5h13v11.5h-13zM3.5 8.5h13M7 3v3M13 3v3'],
  tracking: ['Your tracked time', 'M10 4.5a6.5 6.5 0 1 0 0 13 6.5 6.5 0 0 0 0-13M10 7.5V11l2.3 1.6M8 2.5h4'],
  entries: ['One item for each tracked interval', 'M7.5 5h9M7.5 10h9M7.5 15h9M3.5 5h.01M3.5 10h.01M3.5 15h.01'],
  searches: ['Your starred searches, one in each item', 'M10 3.5l2 4.3 4.7.5-3.5 3.2 1 4.7-4.2-2.4-4.2 2.4 1-4.7-3.5-3.2 4.7-.5z'],
  sessions: ['One item for each session', 'M5 3h10M5 17h10M6 3c0 4 3 5 4 7-1 2-4 3-4 7M14 3c0 4-3 5-4 7 1 2 4 3 4 7'],
}

function draw() {
  const v = core.view(state)
  shown = v
  document.body.classList.toggle('reading', reading)
  $('reading').hidden = !reading
  const range = selectedRows(v)
  const touched = []

  const keep = new Set(), list = []
  for (const x of v.rows) {
    keep.add(x.id)
    let row = rows.get(x.id)
    if (!row) { row = makeRow(x.id); rows.set(x.id, row) }
    const own = systemItems[x.system || (x.board ? 'board' : '')]
    const look = `row${x.kind ? ` k-${x.kind}` : ''}${x.mirror ? ' mirror' : ''}${x.done ? ' done' : ''}${x.parent ? ' parent' : ''}${x.parent && x.collapsed ? ' folded' : ''}${range.has(x.id) ? ' selected' : ''}${x.system ? ' system' : own ? ' isboard' : ''}`
    if (row.className !== look) row.className = look
    const level = v.board ? Math.max(0, x.level - 1) : x.level
    if (row.level !== x.level || row.inset !== level) {
      row.level = x.level
      row.inset = level
      row.style.setProperty('--level', level)
      row.setAttribute('aria-level', x.level + 1)
    }
    const handle = row.querySelector('.handle')
    if (row.own !== own) {
      row.own = own
      handle.replaceChildren(...own ? [svg(own[1])] : [])
    }
    handle.title = own ? `${own[0]}. Click to zoom in, drag to move` : x.mirror ? 'A mirror. Click to open the original, drag to move' : 'Click to zoom in, drag to move'
    const fold = row.querySelector('.fold')
    fold.hidden = !x.parent
    fold.setAttribute('aria-label', x.collapsed ? 'Expand' : 'Collapse')
    fold.setAttribute('aria-expanded', !x.collapsed)
    const body = row.querySelector('.body')
    drawLead(row, body, x)
    paint(body.firstChild, x)
    drawNote(row, body, x, v.cursor)
    drawCode(body, x)
    list.push([x, row])
    if (row.fresh) { touched.push(row); row.fresh = false }
  }
  document.body.classList.toggle('onboard', v.board)
  if (v.board) fillBoard(outline, list, id => run(cmd.addIn(id)), () => run(cmd.addLast()))
  else fill(outline, list.map(([, row]) => row))
  for (const id of rows.keys()) if (!keep.has(id)) rows.delete(id)
  growNotes(touched)
  pane.draw()
  calendar.later()
  reminders.later()

  // The zoomed item is the heading of the page.
  titleBox.hidden = !v.title
  if (v.title) {
    const own = systemItems[v.title.system]
    if (titleBox.dataset.id !== String(v.title.id)) {
      titleBox.replaceChildren(textBox('Title'), ...own ? [svg(own[1])] : [])
      titleBox.dataset.id = v.title.id
    }
    const sheet = v.title.kind === 'code' // its text is not a title
    titleBox.className = `${v.title.done ? 'done' : ''}${own ? ' system' : ''}${sheet ? ' sheetpage' : ''}`
    drawPlace(sheet ? v.crumbs.at(-1) ?? null : undefined)
    paint(titleBox.firstChild, v.title)
    drawNote(titleBox, titleBox, v.title, v.cursor)
    drawCode(titleBox, v.title)
    growNotes([titleBox])
  } else { titleBox.replaceChildren(); delete titleBox.dataset.id; drawPlace() }

  const sheetIn = v.title?.kind === 'code' && v.crumbs.at(-1)
  const crumbs = [el('button', { type: 'button', className: 'home', title: 'Home', ariaLabel: 'Home', onclick: () => zoom(null) }),
    el('button', { type: 'button', className: 'version', title: 'Release notes. Beta: the app still changes and can have errors, so keep backups.',
      ariaLabel: `Version ${version}, beta, release notes`, onclick: showReleases }, el('span', { textContent: version }), el('span', { className: 'beta', textContent: 'beta' })), nameButton]
  for (const c of v.title ? v.crumbs : []) {
    crumbs.push(el('span', { className: 'sep', textContent: '›' }),
      el('button', { type: 'button', textContent: fromDafny(c.text) || 'Untitled', onclick: () => zoom(c.id) }))
  }
  if (v.title) crumbs.push(el('span', { className: 'sep', textContent: '›' }))
  $('crumbs').replaceChildren(...crumbs)
  pane.title(v.title ? `${fromDafny((sheetIn || v.title).text) || 'Untitled'} – Bulletproof` : 'Bulletproof')

  if (document.activeElement !== $('search') && $('search').value !== v.query) $('search').value = v.query
  showSearch()
  drawBacklinks()
  $('completed').classList.toggle('off', v.hideDone)
  $('completed').ariaLabel = `${v.hideDone ? 'Show' : 'Hide'} completed items`
  $('completed').title = `${$('completed').ariaLabel} (${mac ? '⌘' : 'Ctrl+'}O)`
  $('empty').hidden = v.rows.length > 0 || v.title?.kind === 'code' && !v.query
  $('empty').textContent = v.query ? 'Nothing matches this search.'
    : v.hideDone && core.count(state) > 0 ? 'Nothing to show. Completed items are hidden.' : 'Nothing here yet.'
}

/** Over the page of a code block: the item that it is in, and a way there. */
function drawPlace(x) {
  let place = $('place')
  if (x === undefined) { place?.remove(); return }
  if (!place) {
    place = el('button', { type: 'button', id: 'place' }, svg('M8 4.5 3.5 9 8 13.5M4 9h7.5a5 5 0 0 1 5 5v2'), 'Part of', el('span'))
    titleBox.before(place)
  }
  const name = x ? fromDafny(x.text) || 'Untitled' : 'the outline'
  place.lastChild.textContent = name
  place.title = `This is a part of ${x ? `“${name}”` : name}. Click to go there.`
  place.onclick = () => zoom(x ? x.id : null)
}

/** Rows that belong to the selected items, including what is nested in them. */
function selectedRows(v) {
  const c = v.cursor
  const r = new Set()
  if (!c || !('anchor' in c)) return r
  let i = v.rows.findIndex(x => x.id === c.anchor), j = v.rows.findIndex(x => x.id === c.head)
  if (i > j) [i, j] = [j, i]
  if (i < 0) return r
  const top = Math.min(...v.rows.slice(i, j + 1).map(x => x.level))
  while (v.rows[i].level > top) i--
  while (j + 1 < v.rows.length && v.rows[j + 1].level > top) j++
  for (let k = i; k <= j; k++) r.add(v.rows[k].id)
  return r
}

// ----- The cursor in the page -----

const idOf = node => { const r = node?.closest?.('[data-id]'); return !r ? null : r.dataset.id.includes('.') ? r.dataset.id : Number(r.dataset.id) }
const boxOf = (id, field = 'text') => {
  const holder = shown.title?.id === id ? titleBox : rows.get(id)
  return holder?.querySelector('.' + field) ?? null
}

/** Start and end of the selection in a text, in UTF-16 units. */
function caretIn(box) {
  if (box.tagName === 'TEXTAREA') return [box.selectionStart, box.selectionEnd]
  const s = getSelection()
  if (!s.rangeCount || !box.contains(s.anchorNode)) return [0, 0]
  const r = s.getRangeAt(0)
  const before = document.createRange()
  before.selectNodeContents(box)
  before.setEnd(r.startContainer, r.startOffset)
  const a = before.toString().length
  return [a, a + r.toString().length]
}

function setCaret(box, units) {
  if (box.tagName === 'TEXTAREA') { box.setSelectionRange(units, units); return }
  const walk = document.createTreeWalker(box, NodeFilter.SHOW_TEXT)
  let node = null, n = units
  while (walk.nextNode()) {
    node = walk.currentNode
    if (n <= node.length) break
    n -= node.length
  }
  if (node) getSelection().collapse(node, Math.min(n, node.length))
  else getSelection().collapse(box, 0)
}

function placeCursor() {
  const c = shown.cursor
  if (!c) { if (outline.contains(document.activeElement)) document.activeElement.blur(); return }
  if ('anchor' in c) {
    getSelection().removeAllRanges()
    outline.focus({ preventScroll: true })
    rows.get(c.head)?.scrollIntoView({ block: 'nearest' })
    return
  }
  const box = boxOf(c.id, c.field)
  if (!box) return
  box.focus({ preventScroll: true })
  setCaret(box, core.toUnits(box.value ?? box.textContent, c.pos))
  reveal(box)
}

/** How much of the page is behind a keyboard on the screen. Some browsers make
    the page smaller instead, and then it is nothing. */
function covered() {
  const v = visualViewport
  return !v || v.scale > 1.01 ? 0 : Math.max(0, Math.round(innerHeight - v.offsetTop - v.height))
}
const lift = () => document.documentElement.style.setProperty('--keyboard', `${covered()}px`)
for (const type of ['resize', 'scroll']) visualViewport?.addEventListener(type, lift)

function reveal(box) {
  const r = box.getBoundingClientRect()
  const bottom = innerHeight - covered() - 56
  if (r.top < 56) scrollBy(0, r.top - 70)
  else if (r.bottom > bottom) scrollBy(0, Math.min(r.bottom - bottom + 14, r.top - 70))
}

/** Where the cursor is in the page, as the application describes it. */
function pageCursor() {
  const box = document.activeElement
  if (reading || !box?.matches?.('.text, .note')) return null
  const s = box.value ?? box.textContent
  const [a, b] = caretIn(box)
  return { id: idOf(box), field: box.matches('.note') ? 'note' : 'text', pos: core.toPoints(s, b), from: core.toPoints(s, a), box, a, b, length: s.length }
}

/** Tells the application where the cursor is before a command that keeps it. */
function syncCursor() {
  const p = pageCursor()
  if (p) { state = core.step(state, cmd.setCursor(p)); shown.cursor = core.getCursor(state) }
}

document.addEventListener('focusin', e => {
  if (reading) return
  document.body.classList.toggle('editing', !!e.target.closest?.('#outline, #title'))
  if (!e.target.matches?.('.text, .note')) return
  const id = idOf(e.target), field = e.target.matches('.note') ? 'note' : 'text'
  const c = shown.cursor
  if (c && c.id === id && c.field === field) return
  state = core.step(state, cmd.setCursor({ id, field, pos: 0 }))
  // Leaving an empty note removes it, and leaving a selection clears it.
  const wasSpecial = c && ('anchor' in c || c.field === 'note')
  if (wasSpecial || shown.query) draw()
  else shown.cursor = core.getCursor(state)
})
document.addEventListener('focusout', e => {
  if (!e.relatedTarget) setTimeout(() => {
    if (!document.activeElement?.closest?.('#outline, #title')) document.body.classList.remove('editing')
  })
})

// ----- Typing -----

let composing = false
let lastTyped = 0

function typed(box) {
  const id = idOf(box)
  const now = Date.now()
  const join = now - lastTyped < 1200
  lastTyped = now
  const s = box.value ?? box.textContent
  const pos = core.toPoints(s, caretIn(box)[1])
  if (box.matches('.note')) state = core.step(state, cmd.setNote(id, s, pos, join))
  else {
    // Styles that were chosen with nothing selected are for what is typed next.
    const before = shown.title?.id === id ? shown.title : shown.rows.find(r => r.id === id)
    const grown = before ? core.toPoints(s, s.length) - before.text.length : 0
    const kinds = next && next.id === id && grown > 0 && pos - grown === next.pos ? next.kinds : []
    if (!composing) next = null
    state = core.step(state, cmd.setText(id, s, pos, join && !kinds.length, kinds))
  }
  const v = core.view(state)
  shown.cursor = v.cursor
  const x = v.title?.id === id ? v.title : v.rows.find(r => r.id === id)
  const old = shown.title?.id === id ? shown.title : shown.rows.find(r => r.id === id)
  if (x && old) { old.text = x.text; old.note = x.note; old.raw = x.raw }
  if (x && box.matches('.text')) {
    if (!composing) paint(box, x)
    if (box.parentNode === titleBox && x.kind !== 'code') pane.title(`${fromDafny(x.text) || 'Untitled'} – Bulletproof`)
  } else growNotes([box.parentNode])
  // What was typed is also in the mirrors that are on the page.
  if (v.rows.some(r => r.mirror)) draw()
  pane.later()
  calendar.later()
  reminders.later()
  store.changed()
  suggestTags()
}

document.addEventListener('input', e => { if (e.target.matches?.('.text, .note')) typed(e.target) })
document.addEventListener('compositionstart', () => { composing = true })
document.addEventListener('compositionend', e => {
  composing = false
  if (e.target.matches?.('.text')) typed(e.target)
})

// Touch keyboards do not always report keys, so editing that changes the
// structure is also caught here.
document.addEventListener('beforeinput', e => {
  if (!e.target.matches?.('.text')) {
    if (e.target.matches?.('.note') && /^history/.test(e.inputType)) { e.preventDefault(); e.inputType === 'historyUndo' ? actions.undo() : actions.redo() }
    return
  }
  const type = e.inputType
  if (type === 'insertParagraph' || type === 'insertLineBreak') { e.preventDefault(); actions.enter() }
  else if (type === 'historyUndo') { e.preventDefault(); actions.undo() }
  else if (type === 'historyRedo') { e.preventDefault(); actions.redo() }
  else if (type.startsWith('format') || type === 'insertFromDrop' || type === 'deleteByDrag') e.preventDefault()
})

// ----- What keys and buttons do -----

const onRun = make => () => { syncCursor(); const t = target(); if (t) run(make(...t)) }

/** On a board, moves cards to the next column, and columns past the next one. */
function sideways(right, t = null) {
  if (!shown.board) return
  if (!t) syncCursor()
  t ??= target()
  if (!t) return
  if (shown.rows.find(x => x.id === t[0])?.level === 0) return run((right ? cmd.moveDown : cmd.moveUp)(...t))
  const to = core.columnBeside(shown, t[0], right)
  if (to !== null) run(cmd.moveTo(...t, core.original(state, to), 'Last'))
}
/** Shows the items under an item as a board, or as a list again. */
function toggleBoard(id) {
  const own = core.original(state, id), on = !core.isBoard(state, own)
  run(cmd.setBoard(own, on), { focus: false })
  if (on && shown.title?.id !== own) zoom(own)
}

const actions = {
  enter() { const p = pageCursor(); if (p) run(cmd.enter(p.id, p.from, p.pos)) },
  indent: onRun(cmd.indent),
  outdent: onRun(cmd.outdent),
  moveUp: onRun(cmd.moveUp),
  moveDown: onRun(cmd.moveDown),
  moveLeft: () => sideways(false),
  moveRight: () => sideways(true),
  delete: onRun(cmd.delete),
  duplicate: onRun(cmd.duplicate),
  toggleDone: onRun(cmd.toggleDone),
  /** Copies the address of an item, with its text for places that show links. */
  copyLink() {
    syncCursor()
    const t = target()
    if (!t) return
    state = core.step(state, core.timing.giveRefs(t[0], t[0]))
    store.changed()
    const plain = core.linkTo(app, core.refOf(state, t[0]))
    mirrorClip = { plain, html: el('a', { href: plain, textContent: nameOf(core.itemOf(state, t[0])) }).outerHTML }
    const done = document.execCommand('copy')
    mirrorClip = null
    notice('mirror', done ? 'The link is copied. Paste it in an item, or over a selected text.' : 'This could not be copied.', [])
    clearTimeout(mirrorWait)
    mirrorWait = setTimeout(() => clearNotice('mirror'), 5000)
  },
  copyMirror() {
    syncCursor()
    const t = target()
    if (!t) return
    state = core.step(state, core.timing.giveRefs(...t))
    store.changed()
    mirrorClip = core.copyMirrors(state, ...t)
    // The browser asks for what to copy, see copyOut.
    const done = mirrorClip && document.execCommand('copy')
    mirrorClip = null
    notice('mirror', done ? 'Copied as a mirror. Paste it where the item should be too.' : 'This could not be copied.', [])
    clearTimeout(mirrorWait)
    mirrorWait = setTimeout(() => clearNotice('mirror'), 5000)
  },
  copyMarkdown() {
    syncCursor()
    const t = target(), plain = t && core.copyMarkdown(state, ...t)
    if (!plain) return
    mirrorClip = { plain }
    const done = document.execCommand('copy')
    mirrorClip = null
    notice('mirror', done ? 'Copied as Markdown.' : 'This could not be copied.', [])
    clearTimeout(mirrorWait)
    mirrorWait = setTimeout(() => clearNotice('mirror'), 5000)
  },
  undo() { lastTyped = 0; if (cutClip) { pastedClip = cutClip; cutClip = null } turn(cmd.undo(), 'undo', core.canUndo(state)) },
  redo() { lastTyped = 0; turn(cmd.redo(), 'redo', core.canRedo(state)) },
  note() {
    const p = pageCursor()
    if (!p) return
    if (p.field === 'note') run(cmd.setCursor({ id: p.id, field: 'text', pos: 1e9 }))
    else run(cmd.setCursor({ id: p.id, field: 'note', pos: 1e9 }))
  },
  fold(collapsed) {
    syncCursor()
    const t = target()
    if (t) run(cmd.setCollapsed(t[1], collapsed ?? !shown.rows.find(r => r.id === t[1])?.collapsed))
  },
  zoomIn() { const t = target(); if (t) { syncCursor(); zoom(t[1], true) } },
  zoomOut() { if (shown.title) run(cmd.zoomOut()) },
  home() { zoom(null) },
  hideDone() { syncCursor(); run(cmd.toggleHideDone()) },
  search() { document.body.classList.add('searching'); $('search').focus(); $('search').select() },
  itemMenu() {
    const t = target()
    if (t && shown.rows.some(r => r.id === t[1])) { syncCursor(); rowMenu(t[1], document.querySelector('#touchbar [data-do=itemMenu]')) }
  },
  star() { syncCursor(); const t = target(); if (t) run(core.timing.toggleStar(t[1])) },
  move: moveDialog,
  jump: jumpDialog,
}

const nameOf = x => fromDafny(x.text) || 'Untitled'
const pathOf = x => x.path.map(nameOf).join(' › ')

/** Moves what is selected to another place, which is chosen by its name. */
function moveDialog() {
  syncCursor()
  const c = shown.cursor, t = target()
  if (!t || !boxOf(t[1])?.closest('.row')) return
  const top = selectedRows('anchor' in c ? shown : { ...shown, cursor: { anchor: t[0], head: t[1] } })
  const moving = [...top].flatMap(key => core.under(state, key))
  const name = t[0] === t[1] ? `“${nameOf(shown.rows.find(r => r.id === t[0]))}”` : 'these items'
  const go = (to, place, where) => {
    run(cmd.moveTo(...t, to, place))
    notice('moved', `Moved to ${where}.`, [['Go there', () => zoom(place === 'Last' ? to : null)], ['Undo', actions.undo]])
    clearTimeout(movedWait)
    movedWait = setTimeout(() => clearNotice('moved'), 8000)
  }
  const root = core.lastRoot(state, moving)
  choose(ask, {
    title: `Move ${name} to`, placeholder: 'Part of the name of an item',
    list: q => [
      ...root !== null && 'home top level'.includes(q.toLowerCase()) ? [{ label: 'Home', detail: 'At the end of the top level', act: () => go(root, 'Following', 'the end of the top level') }] : [],
      ...(q ? core.choices(state, q, moving, 30) : core.stars(state).items.filter(x => !moving.includes(x.id)))
        .map(x => ({ label: nameOf(x), detail: pathOf(x), act: () => go(x.id, 'Last', `“${nameOf(x)}”`) })),
    ],
  })
}
let movedWait = 0

const sign = d => { const s = svg(d); s.classList.add('sign'); return s }
const STAR = systemItems.searches[1], GLASS = 'M9 3.5a5.5 5.5 0 1 0 0 11 5.5 5.5 0 0 0 0-11M13 13l4 4'

/** Goes to an item by its name, and lists what is starred. */
function jumpDialog() {
  search() // what was typed just now
  const { title, query } = shown
  const starred = title && core.isStarred(state, title.id), kept = query && core.stars(state).searches.includes(query.trim())
  choose(ask, {
    title: 'Go to', placeholder: 'Part of the name of an item', none: 'Type the name of an item. Items and searches with a star show here.',
    list: q => {
      const all = core.stars(state), has = s => q.toLowerCase().split(/\s+/).every(w => s.toLowerCase().includes(w))
      const items = all.items.filter(x => has(nameOf(x))), known = new Set(items.map(x => x.id))
      return [
        ...items.map(x => ({ label: nameOf(x), detail: pathOf(x), sign: sign(STAR), act: () => zoom(x.id) })),
        ...all.searches.filter(has).map(s => ({ label: s, detail: 'Search', sign: sign(GLASS), act: () => { zoom(null); run(cmd.search(s), { focus: false }) } })),
        ...(q ? core.choices(state, q, [], 30) : []).filter(x => !known.has(x.id) && x.path.at(-1)?.system !== 'searches').map(x => ({ label: nameOf(x), detail: pathOf(x), act: () => zoom(x.id) })),
      ]
    },
    extra: reading ? [] : query ? [[kept ? 'Take the star off this search' : 'Star this search', () => run(core.timing.toggleSearch(query), { focus: false })]]
      : title ? [[starred ? 'Take the star off this page' : 'Star this page', () => run(core.timing.toggleStar(title.id), { focus: false })]] : [],
  })
}

/** What an item can be. */
const kinds = [
  ['Heading 1', 'h1', 'title'], ['Heading 2', 'h2', 'title'], ['Heading 3', 'h3', 'title'], ['To-do', 'todo', 'todo task checkbox'],
  ['Numbered item', 'number', 'list ordered'], ['Quote', 'quote', ''], ['Code block', 'code', 'program'], ['Markdown note', 'markdown', 'page document'], ['Divider', 'divider', 'line'], ['Ordinary item', '', 'plain bullet'],
]
/** Makes items something else. The code of a code block is its note. */
function setKind(kind, x, y = x) {
  if (kind === 'markdown') {
    // The first word of a code block says what it is written in.
    const item = shown.title?.id === x ? shown.title : shown.rows.find(r => r.id === x), text = item ? fromDafny(item.text) : ''
    if (!/^(markdown|md)\b/i.test(text)) run(cmd.setText(x, `markdown ${text}`.trim(), 8, false), { focus: false })
    kind = 'code'
  }
  run(cmd.setKind(x, y, kind))
  if (kind === 'code' && x === y) run(cmd.setCursor({ id: x, field: 'note', pos: 1e9 }))
}

/** What can be chosen after typing "/" in an item. */
const slash = [
  ['Complete', '', () => actions.toggleDone()],
  ['Note', 'description', () => run(cmd.setCursor({ id: shown.cursor.id, field: 'note', pos: 1e9 }))],
  ['Today', 'date', () => insert(core.dayText(wall()))],
  ['Tomorrow', 'date', () => insert(core.dayText(wall() + 86400))],
  ...kinds.map(([label, kind, more]) => [label, more, () => setKind(kind, shown.cursor.id), true]),
  ['Board', 'columns cards kanban', () => toggleBoard(shown.cursor.id)],
  ['Move to…', '', () => moveDialog()],
  ['Star', 'favourite', () => actions.star()],
  ['Zoom in', 'open', () => actions.zoomIn()],
  ...atSide ? [] : [['Open at the side', 'split pane second', () => openSide(shown.cursor.id)]],
  ['Duplicate', 'copy', () => actions.duplicate()],
  ['Copy as mirror', '', () => actions.copyMirror()],
  ['Copy as Markdown', 'export', () => actions.copyMarkdown()],
  ['Mirror of an item', 'insert', () => insert('((')],
  ['Link to an item', 'insert', () => insert('[[')],
  ['Copy link', 'address', () => actions.copyLink()],
  ['Collapse', 'fold', () => actions.fold(true)],
  ['Expand', 'unfold', () => actions.fold(false)],
  ['Timed tasks', 'use timer', () => run(core.timing.toggleTimed(shown.cursor.id))],
  ['Go to…', 'jump', () => jumpDialog()],
  ['Delete', 'remove', () => actions.delete()],
]

/** Puts a text at the cursor. */
function insert(s) {
  const p = pageCursor()
  if (!p) return
  const text = p.box.textContent, before = text.slice(0, p.a) + s
  run(cmd.setText(p.id, before + text.slice(p.b), core.toPoints(before, before.length), false))
  suggestTags()
}

/** After "/", suggests commands. The text that was typed for it goes away. */
function suggestCommands(box, text, typed, end) {
  const id = idOf(box), start = end - typed[1].length - 1, want = typed[1].toLowerCase()
  const list = slash.filter(([name, more, , row]) => !(row && box.parentNode === titleBox) && (`${name} ${more}`.toLowerCase().split(' ').some(w => w.startsWith(want)) || name.toLowerCase().startsWith(want)))
  suggest.show(list.map(([label, , act]) => ({ label, act })), caretSpot(box), x => {
    lastTyped = 0
    const rest = text.slice(0, start) + text.slice(end)
    run(cmd.setText(id, rest, core.toPoints(rest, start), false))
    x.act()
  }, 0)
}

function zoom(id, focus = false) {
  if (id === core.zoomOf(state)) return
  run(cmd.zoomTo(id), { focus })
}

addEventListener('popstate', e => run(cmd.zoomTo(e.state?.outline === outlines.mine ? e.state.zoom : null), { zoomed: true, focus: false }))

/** Whether the caret is on the first or last line of a text that wraps. */
function onEdgeLine(p, down) {
  if (p.a !== p.b) return false
  if (p.field === 'note') return down ? !p.box.value.slice(p.b).includes('\n') : !p.box.value.slice(0, p.a).includes('\n')
  const s = getSelection()
  const spots = s.rangeCount ? s.getRangeAt(0).getClientRects() : []
  if (!spots.length) return true
  const spot = spots[down ? spots.length - 1 : 0], box = p.box.getBoundingClientRect()
  return down ? spot.bottom > box.bottom - spot.height * 0.8 : spot.top < box.top + spot.height * 0.8
}

function caretX(p) {
  const s = getSelection()
  const spot = p.field === 'text' && s.rangeCount ? s.getRangeAt(0).getClientRects()[0] : null
  return spot?.left ?? p.box.getBoundingClientRect().left
}

function goTo(p, down, x) {
  const boxes = [...(shown.title ? titleBox.querySelectorAll('.text, .note') : []), ...outline.querySelectorAll('.text, .note')]
  const next = boxes[boxes.indexOf(p.box) + (down ? 1 : -1)]
  if (!next) return
  next.focus({ preventScroll: true })
  const size = (next.value ?? next.textContent).length
  if (x === null) setCaret(next, down ? 0 : size)
  else if (next.matches('.note')) setCaret(next, down ? 0 : size)
  else {
    const r = next.getBoundingClientRect()
    const y = down ? r.top + 8 : r.bottom - 8
    reveal(next)
    const spot = document.caretPositionFromPoint?.(x, y) ?? document.caretRangeFromPoint?.(x, y)
    const node = spot?.offsetNode ?? spot?.startContainer
    if (node && next.contains(node)) getSelection().collapse(node, spot.offset ?? spot.startOffset)
    else setCaret(next, x > r.left + 4 ? size : 0)
  }
  reveal(next)
}

document.addEventListener('keydown', e => {
  if (e.isComposing || e.keyCode === 229 || $('dialog').open || !$('menu').hidden) return
  const { key, code, shiftKey: shift, altKey: alt } = e
  const mod = mac ? e.metaKey : e.ctrlKey
  const other = mac ? e.ctrlKey : e.metaKey
  const done = f => { e.preventDefault(); f() }
  // What Workflowy calls Alt+Shift on Windows is Command+Shift on a Mac.
  const altish = mac ? mod && !alt : alt && !mod

  // Anywhere.
  if (e.target.closest?.('.pane input')) return
  if (mod && !alt && !other) {
    if (code === 'KeyZ') return done(shift ? actions.redo : actions.undo)
    if (code === 'KeyY' && !shift) return done(actions.redo)
    if (code === 'KeyO' && !shift) return done(actions.hideDone)
    if (code === 'KeyS' && !shift) return done(() => store.flush())
    if (key === "'") return done(actions.home)
    if (key === '/') return done(showHelp)
    if (code === 'KeyJ' && !shift) return done(jumpDialog)
    if (code === 'Period' && shift) return done(larger)
    if (code === 'Comma' && shift) return done(smaller)
  }
  if (altish && !shift && code === 'Comma') return done(actions.zoomOut)
  if (e.target === $('search')) return searchKey(e)
  if (e.target.closest?.('button, a, select, summary')) return

  const range = shown.cursor && 'anchor' in shown.cursor && document.activeElement === outline
  const p = pageCursor()
  if (key === 'Escape') {
    if (range) return done(() => run(cmd.setCursor({ id: shown.cursor.head, field: 'text', pos: 1e9 })))
    return done(actions.search)
  }
  if (!p && !mod && !alt && !e.target.closest?.('input, textarea')) {
    if (reading) return // the space bar scrolls
    if (code === 'Space' && !shift && pane.space()) return e.preventDefault()
    if (code === 'KeyI' && !shift && pane.interrupt()) return e.preventDefault()
  }
  if (!p && !range) return
  if (mod && !other && !alt) {
    const kind = shift ? { KeyX: 's', KeyC: 'c', KeyH: format.highlight }[code] : { KeyB: 'b', KeyI: 'i', KeyU: 'u' }[code]
    if (kind) return done(() => style(kind))
    if (code === 'KeyK' && !shift) return done(linkDialog)
    if (key === 'Enter' && !shift) return done(actions.toggleDone)
    if (key === 'Backspace' && shift) return done(actions.delete)
    if (key === 'ArrowUp' && !shift) return done(() => actions.fold(true))
    if (key === 'ArrowDown' && !shift) return done(() => actions.fold(false))
  }
  if (e.ctrlKey && code === 'Space') return done(() => actions.fold())
  if (altish && !shift && code === 'Period') return done(actions.zoomIn)
  if (shown.board && shift && (mac ? e.ctrlKey && !e.metaKey && !alt : altish) && (key === 'ArrowLeft' || key === 'ArrowRight')) return done(key === 'ArrowLeft' ? actions.moveLeft : actions.moveRight)
  if ((altish && shift) || (alt && !mod && !shift)) {
    if (key === 'ArrowUp') return done(actions.moveUp)
    if (key === 'ArrowDown') return done(actions.moveDown)
  }
  if (altish && shift && code === 'KeyD') return done(actions.duplicate)
  if (altish && shift && code === 'KeyM') return done(actions.copyMirror)
  if (key === 'Tab' && !mod && !alt) {
    if (p?.field === 'note') {
      if (!shift && p.box.closest('.k-code')) done(() => document.execCommand('insertText', false, '  '))
      return
    }
    return done(shift ? actions.outdent : actions.indent)
  }

  if (range) {
    if (shift && (key === 'ArrowDown' || key === 'ArrowUp')) return done(() => run(cmd.extend(key === 'ArrowDown')))
    if (key === 'ArrowDown' || key === 'ArrowUp' || key === 'Enter') {
      return done(() => run(cmd.setCursor({ id: shown.cursor.head, field: 'text', pos: 1e9 })))
    }
    if (key === 'Backspace' || key === 'Delete') return done(actions.delete)
    if (mod && code === 'KeyA') {
      const top = shown.rows
      if (top.length) return done(() => run(cmd.setCursor({ anchor: top[0].id, head: top[top.length - 1].id })))
    }
    return
  }

  if (p.field === 'note') {
    if ((key === 'Enter' && shift) || (key === 'Backspace' && p.length === 0)) return done(actions.note)
  } else {
    if (key === 'Enter' && shift) return done(actions.note)
    if (key === 'Enter' && !mod && !alt) return done(actions.enter)
    if (key === 'Backspace' && p.a === 0 && p.b === 0 && !mod) return done(() => run(cmd.backspace(p.id)))
    if (key === 'Delete' && p.a === p.length && !mod) return done(() => run(cmd.deleteForward(p.id)))
    if (mod && code === 'KeyA' && p.a === 0 && p.b === p.length && p.box.parentNode !== titleBox) {
      return done(() => run(cmd.setCursor({ anchor: p.id, head: p.id })))
    }
    if (shift && !mod && !alt && (key === 'ArrowUp' || key === 'ArrowDown') && p.box.parentNode !== titleBox) {
      return done(() => { syncCursor(); run(cmd.extend(key === 'ArrowDown')) })
    }
  }
  if (!shift && !mod && !alt) {
    if (key === 'ArrowUp' && onEdgeLine(p, false)) return done(() => goTo(p, false, caretX(p)))
    if (key === 'ArrowDown' && onEdgeLine(p, true)) return done(() => goTo(p, true, caretX(p)))
    if (key === 'ArrowLeft' && p.a === 0 && p.b === 0) return done(() => goTo(p, false, null))
    if (key === 'ArrowRight' && p.a === p.length) return done(() => goTo(p, true, null))
  }
})

// ----- Formatting -----

let next = null // styles for what is typed next, at a place in a text

/** The texts that are selected, as [id, from, to, box], or null. */
function selectedText() {
  const p = pageCursor()
  return p && p.field === 'text' && p.a !== p.b ? p : null
}

function style(kind) {
  const c = shown.cursor
  if (c && 'anchor' in c) return run(cmd.styleRun(c.anchor, c.head, kind))
  const p = selectedText()
  if (p) {
    run(cmd.style(p.id, p.from, p.pos, kind))
    selectIn(p.id, p.a, p.b)
    return
  }
  const at = pageCursor()
  if (!at || at.field === 'note' || kind.startsWith('a:')) return
  const kinds = next && next.id === at.id && next.pos === at.pos ? next.kinds : []
  next = { id: at.id, pos: at.pos, kinds: kinds.includes(kind) ? kinds.filter(k => k !== kind) : [...kinds, kind] }
}

function selectIn(id, a, b) {
  const box = boxOf(id)
  if (!box) return
  const spot = units => {
    const walk = document.createTreeWalker(box, NodeFilter.SHOW_TEXT)
    let node = null, n = units
    while (walk.nextNode()) { node = walk.currentNode; if (n <= node.length) break; n -= node.length }
    return node ? [node, Math.min(n, node.length)] : [box, 0]
  }
  getSelection().setBaseAndExtent(...spot(a), ...spot(b))
}

function linkDialog() {
  let p = selectedText()
  if (!p) {
    // Without a selection, this is about the link or the word at the cursor.
    const at = pageCursor()
    if (!at || at.field === 'note') return
    const text = at.box.textContent
    let from = 0, to = 0, i = 0
    for (const x of at.box.childNodes) {
      if (x.dataset?.href && i <= at.b && at.b <= i + x.textContent.length) { from = i; to = i + x.textContent.length }
      i += x.textContent.length
    }
    if (from === to) {
      from = text.slice(0, at.b).search(/\S*$/)
      to = at.b + text.slice(at.b).match(/^\S*/)[0].length
    }
    if (from === to) return
    p = { id: at.id, a: from, b: to, from: core.toPoints(text, from), pos: core.toPoints(text, to), box: at.box }
  }
  let i = 0, had = ''
  for (const x of p.box.childNodes) {
    if (x.dataset?.href && i < p.b && p.a < i + x.textContent.length) had = x.dataset.href
    i += x.textContent.length
  }
  const input = el('input', { type: 'url', className: 'linkbox', value: had, placeholder: 'https://', ariaLabel: 'Address' })
  const set = kind => { run(cmd.style(p.id, p.from, p.pos, 'a:')); if (kind) run(cmd.style(p.id, p.from, p.pos, kind)); selectIn(p.id, p.a, p.b) }
  const save = () => {
    const v = input.value.trim().replace(/\s/g, '%20')
    set(!v ? '' : `a:${/^(https?:\/\/|mailto:)/.test(v) ? v : v.includes('@') && !v.includes('/') ? `mailto:${v}` : `https://${v}`}`)
  }
  input.onkeydown = e => { if (e.key === 'Enter') { e.preventDefault(); e.stopPropagation(); $('dialog').close(); save() } }
  ask('Link', input, [...(had ? [['Remove link', () => set('')]] : []), ['Cancel'], ['Save', save, true]])
  input.focus()
  input.select()
}

const format = makeFormatBar({
  apply: style,
  link: linkDialog,
  /** Whether everything that is selected has a style. */
  has(kind) {
    const c = shown.cursor
    if (c && 'anchor' in c) {
      const all = [...selectedRows(shown)].map(id => rows.get(id).querySelector('.text')).filter(b => b.textContent)
      return all.length > 0 && all.every(b => [...b.childNodes].every(n => n.classList?.contains(`f-${kind}`)))
    }
    const p = selectedText()
    if (!p) return false
    let i = 0
    return [...p.box.childNodes].every(n => {
      const from = i
      i += n.textContent.length
      return i <= p.a || from >= p.b || (kind === 'link' ? !!n.dataset?.href : !!n.classList?.contains(`f-${kind}`))
    })
  },
  where() {
    const c = shown.cursor
    if (c && 'anchor' in c) return rows.get(c.head)?.getBoundingClientRect() ?? null
    return selectedText() ? getSelection().getRangeAt(0).getBoundingClientRect() : null
  },
})
let formatWait = 0
function offerFormat() {
  clearTimeout(formatWait)
  formatWait = setTimeout(() => {
    const some = !$('dialog').open && $('menu').hidden && !sweep && (selectedText() || (shown.cursor && 'anchor' in shown.cursor && document.activeElement === outline))
    if (some) format.show()
    else format.hide()
  }, 120)
}
document.addEventListener('selectionchange', () => { offerFormat(); if (suggest.open) suggestTags() })
document.addEventListener('pointerup', offerFormat)
addEventListener('scroll', () => { format.hide(); offerFormat(); suggest.hide() }, { passive: true })

// ----- Tags -----

const suggest = makeSuggestions()

/** Suggests tags that go on from what is typed before the cursor. */
function suggestTags() {
  const box = document.activeElement, inSearch = box === $('search')
  if (!inSearch && !box?.matches?.('.text')) return suggest.hide()
  const text = inSearch ? box.value : box.textContent
  const [a, b] = inSearch ? [box.selectionStart, box.selectionEnd] : caretIn(box)
  const mirror = !inSearch && a === b && text.slice(0, b).match(/\(\(([^()]*)$/)
  if (mirror) return suggestMirrors(box, text, mirror, b)
  const link = !inSearch && a === b && text.slice(0, b).match(/\[\[([^[\]]*)$/)
  if (link) return suggestLinks(box, text, link, b)
  const command = !inSearch && a === b && text.slice(0, b).match(/(?:^|\s)\/([a-z0-9 -]{0,20})$/i)
  if (command && !command[1].startsWith(' ')) return suggestCommands(box, text, command, b)
  const from = a === b ? core.tagStart(text, core.toPoints(text, b)) : null
  if (from === null) return suggest.hide()
  const start = core.toUnits(text, from), typed = text.slice(start, b).toLowerCase()
  const list = core.tags(state).filter(t => t.key.startsWith(typed) && t.key !== typed).slice(0, 8)
  suggest.show(list.map(t => ({ label: t.name, detail: String(t.count) })), inSearch ? box.getBoundingClientRect() : caretSpot(box), t => {
    const rest = text.slice(b).replace(/^ /, ''), done = `${text.slice(0, start)}${t.label} `
    if (inSearch) { box.value = done.trimEnd() + (rest ? ` ${rest}` : ''); search() }
    else run(cmd.setText(idOf(box), done + rest, core.toPoints(done, done.length), false))
  })
}

const caretSpot = box => getSelection().getRangeAt(0).getClientRects()[0] ?? box.getBoundingClientRect()

/** After "((", suggests items to put a mirror of here. */
function suggestMirrors(box, text, typed, end) {
  const id = idOf(box), start = typed.index
  const list = core.choices(state, typed[1], [id], 8)
  suggest.show(list.map(x => ({ label: fromDafny(x.text), detail: fromDafny(x.path.at(-1)?.text ?? []), id: x.id })), caretSpot(box), x => {
    lastTyped = 0
    const rest = text.slice(0, start) + text.slice(end)
    state = core.step(state, cmd.setText(id, rest, core.toPoints(rest, start), false))
    state = core.step(state, core.timing.giveRefs(x.id, x.id))
    run(cmd.putMirror(x.id, id))
  }, 0)
}

/** After "[[", suggests items to link to. */
function suggestLinks(box, text, typed, end) {
  const id = idOf(box), start = typed.index
  suggest.show(core.choices(state, typed[1], [id], 8).map(x => ({ label: nameOf(x), detail: fromDafny(x.path.at(-1)?.text ?? []), id: x.id })), caretSpot(box), x => putLink(id, text, start, end, x.id), 0)
}
/** Puts a link to the item `to` in place of a part of a text. */
function putLink(id, text, start, end, to) {
  lastTyped = 0
  state = core.step(state, core.timing.giveRefs(to, to))
  const name = nameOf(core.itemOf(state, to)).trim(), all = `${text.slice(0, start)}${name} ${text.slice(end).replace(/^ /, '')}`
  const from = core.toPoints(all, start), until = core.toPoints(all, start + name.length)
  state = core.step(state, cmd.setText(id, all, until + 1, false))
  state = core.step(state, cmd.style(id, from, until, `a:${core.linkTo(app, core.refOf(state, to))}`))
  run(cmd.setCursor({ id, field: 'text', pos: until + 1 }))
}
/** The address of an item here becomes a link with its text. */
function pasteLink(p, address) {
  const ref = p.field === 'text' && address.startsWith(`${app}#`) && core.refIn(address), to = ref && core.byRef(state, ref)
  if (!ref || to === null) return false
  putLink(p.id, p.box.textContent, p.a, p.b, to)
  return true
}

// ----- Links between items -----

const app = location.origin + location.pathname
/** Goes to the item of an address. False if it is not one of an item here. */
function follow(address) {
  const ref = core.refIn(address), id = ref && core.byRef(state, ref)
  if (!ref || (id === null && !address.startsWith(`${app}#`))) return false
  if (id !== null) { syncCursor(); zoom(id); scrollTo(0, 0) } else notice('link', 'The item of this link is not in this outline. It was deleted, or it is in another outline.', [['Close', () => {}]])
  return true
}
/** Opens the item in the address of the page. */
function followHash() {
  const address = location.href
  if (!core.refIn(address)) return false
  history.replaceState(spot(core.zoomOf(state)), '', location.pathname + location.search)
  return follow(address)
}
addEventListener('hashchange', followHash)

// ----- Side by side -----

const side = makeSide()
/** Shows an item next to this page, or closes what is there. */
async function openSide(id) {
  if (id === null) return side.open()
  // The page at the side finds it by its reference.
  state = core.step(state, core.timing.giveRefs(id, id))
  const ref = core.refOf(state, id)
  store.changed()
  await store.flush()
  side.open(ref)
}
if (atSide) beSide({
  async show(ref) { await store.pull(); if (ref) follow(core.linkTo(app, ref)) },
  reading(on) { if (on !== reading) setReading(on) },
})

/** A row for an item in a list outside the outline. It goes to the item, among
    the items around it. */
const entry = x => el('button', { type: 'button', className: `found${x.done ? ' done' : ''}`, onclick: () => showItem(x) }, nameOf(x), x.path.length ? el('small', { textContent: x.path.map(nameOf).join(' › ') }) : null)

function showItem(x) {
  run(cmd.zoomTo(x.done && shown.hideDone ? x.id : x.path.at(-1)?.id ?? null), { focus: false })
  run(cmd.setCursor({ id: x.id, field: 'text', pos: 1e9 }), { focus: true })
  around.went()
}

let backFor = [] // what the list was made from
let backWait = 0
/** The items that link to the one that is open. Soon, because looking for them
    should not hold up typing. */
function drawBacklinks() {
  const id = shown.title?.id ?? null, items = state.dtor_doc.dtor_items
  if (backFor[0] === id && backFor[1] === items) return
  if (backFor[0] !== id) $('backlinks').hidden = true
  clearTimeout(backWait)
  backWait = setTimeout(() => {
    backFor = [id, items]
    const ref = id === null ? '' : core.refOf(state, id), list = ref ? core.backlinks(state, ref) : []
    $('backlinks').hidden = !list.length
    $('backlinks').replaceChildren(el('h2', { textContent: 'Linked from' }), ...list.map(entry))
  }, backFor[0] === id ? 400 : 30)
}

// ----- Clipboard -----

const OWN = 'application/x-bulletproof'
// Items that were cut keep their recorded time when they are pasted, but only
// once, so that no time is counted twice.
let cutClip = null
let pastedClip = null
let mirrorClip = null // what to copy instead of the selection
let mirrorWait = 0

const give = (e, clip) => {
  e.preventDefault()
  e.clipboardData.setData('text/plain', clip.plain)
  if (clip.html) e.clipboardData.setData('text/html', clip.html)
  if (clip.own) e.clipboardData.setData(OWN, clip.own)
}

function copyOut(e, cut) {
  if (mirrorClip) return give(e, mirrorClip)
  if (e.target.closest?.('#search, .pane') || $('dialog').open) return
  const p = pageCursor()
  if (p && p.a !== p.b) {
    if (p.field === 'note') return
    const part = core.copyText(state, p.id, p.from, p.pos)
    give(e, part)
    if (cut) run(cmd.setText(p.id, p.box.textContent.slice(0, p.a) + p.box.textContent.slice(p.b), p.from, false))
    return
  }
  if (!p && !(shown.cursor && 'anchor' in shown.cursor)) return
  const t = p ? [p.id, p.id] : target()
  const clip = core.copy(state, ...t, cut)
  if (!clip) return
  give(e, clip)
  if (cut) { actions.delete(); cutClip = clip.own }
}
document.addEventListener('copy', e => copyOut(e, false))
document.addEventListener('cut', e => copyOut(e, true))

// Ctrl+Shift+V pastes a text as it is. The browser does not tell it in the event.
let rawPaste = false
document.addEventListener('keydown', e => { rawPaste = (e.ctrlKey || e.metaKey) && e.shiftKey && e.key.toLowerCase() === 'v' }, true)
document.addEventListener('keyup', () => { rawPaste = false }, true)

document.addEventListener('paste', e => {
  if (reading || e.target.closest?.('#search, .pane, .note, dialog, select')) return
  const data = e.clipboardData
  const raw = rawPaste && !!data.getData('text/plain').trim()
  const parts = [raw ? '' : data.getData(OWN), raw ? '' : data.getData('text/html'), data.getData('text/plain')]
  const paste = (id, a, b) => raw ? cmd.pasteRaw(id, a, b, parts[2]) : cmd.paste(id, a, b, ...parts)
  if (!parts.some(Boolean)) return
  e.preventDefault()
  lastTyped = 0
  if (parts[0] && parts[0] === pastedClip) parts[0] = core.asCopy(parts[0])
  if (parts[0] && parts[0] === cutClip) { pastedClip = cutClip; cutClip = null }
  try {
    const p = pageCursor()
    // An address that is pasted over a text becomes its link.
    if (!raw && p && p.a !== p.b && /^(https?:\/\/|mailto:)\S+$/.test(parts[2].trim()) && !/^https?:\/\/\S+$/.test(p.box.textContent.slice(p.a, p.b))) {
      return style(`a:${parts[2].trim()}`)
    }
    if (!raw && p && pasteLink(p, parts[2].trim())) return
    if (p) return run(paste(p.id, p.from, p.pos))
    if (!shown.cursor) state = core.step(state, cmd.addLast())
    const c = core.getCursor(state)
    run(paste(c.id ?? c.head, 1e9, 1e9))
  } catch (error) {
    console.error(error)
    notice('paste', 'This could not be pasted. Nothing was changed.', [['Close', () => {}]])
  }
})

// ----- Mouse and touch -----

let press = null // a press on a bullet, which may become a drag
let sweep = null // a press in a text, which may become a selection of items

document.addEventListener('pointerdown', e => {
  if (!$('menu').hidden && !e.target.closest('#menu')) closeMenu()
  if (e.button !== 0) return
  const handle = e.target.closest('.handle')
  if (handle) {
    e.preventDefault()
    press = { id: idOf(handle), x: e.clientX, y: e.clientY, pointer: e.pointerId, drag: false }
    if (e.pointerType !== 'mouse' && handle.closest('#outline')) press.hold = setTimeout(() => { const { id } = press; endDrag(); held = true; syncCursor(); rowMenu(id, handle) }, HOLD)
    return
  }
  const text = e.target.closest('#outline .text')
  if (!text || reading) return
  const c = shown.cursor
  if (e.shiftKey && c) {
    e.preventDefault()
    run(cmd.setCursor({ anchor: c.anchor ?? c.id, head: idOf(text) }))
  } else if (e.pointerType === 'mouse') sweep = { id: idOf(text), head: null }
})
// The browser would otherwise move the focus after a shift-click.
document.addEventListener('mousedown', e => {
  if (e.target.closest('.handle, #touchbar') || (!reading && e.shiftKey && e.target.closest('#outline .text'))) e.preventDefault()
})

document.addEventListener('pointermove', e => {
  if (press) return dragOver(e)
  if (!sweep || !(e.buttons & 1)) { sweep = null; return }
  const row = document.elementFromPoint(e.clientX, e.clientY)?.closest('#outline .row')
  const id = row && idOf(row)
  if (id === null || (id === sweep.id && sweep.head === null) || id === sweep.head) return
  sweep.head = id
  run(cmd.setCursor({ anchor: sweep.id, head: id }))
})

document.addEventListener('pointerup', e => {
  sweep = null
  if (!press) return
  const { id, drag, drop, x, y } = press
  endDrag()
  if (!drag) zoom(id)
  else if (drop && e.altKey) {
    state = core.step(state, core.timing.giveRefs(x ?? id, y ?? id))
    run(cmd.mirrorTo(x ?? id, y ?? id, drop.id, drop.place))
  } else if (drop) run(cmd.moveTo(x ?? id, y ?? id, drop.id, drop.place))
})
document.addEventListener('pointercancel', () => { sweep = null; endDrag() })

const HOLD = 500 // a finger that rests on a bullet for this long opens its menu
// Lifting it is not a click on what the menu put under it.
let held = false
document.addEventListener('pointerdown', () => { held = false }, true)
document.addEventListener('click', e => { if (held) { held = false; e.preventDefault(); e.stopPropagation() } }, true)
// The browser has a menu of its own for that.
document.addEventListener('contextmenu', e => { if (e.pointerType !== 'mouse' && e.target.closest?.('.handle')) e.preventDefault() })

function endDrag() {
  clearTimeout(press?.hold)
  press = null
  $('drop')?.remove()
  outline.querySelectorAll('.dragged').forEach(r => r.classList.remove('dragged'))
}

function dragOver(e) {
  if (e.pointerId !== press.pointer) return
  if (!press.drag) {
    if (reading || Math.hypot(e.clientX - press.x, e.clientY - press.y) < 6) return
    press.drag = true
    clearTimeout(press.hold)
    // Dragging one of the selected items drags all of them.
    const picked = selectedRows(shown)
    const c = shown.cursor
    ;[press.x, press.y] = picked.has(press.id) ? [c.anchor, c.head] : [press.id, press.id]
    const moving = picked.has(press.id) ? picked : selectedRows({ ...shown, cursor: { anchor: press.id, head: press.id } })
    press.moving = moving
    for (const id of moving) rows.get(id)?.classList.add('dragged')
  }
  press.drop = null
  if (shown.board) return dragOnBoard(e)
  const list = [...outline.children]
  const row = list.find(r => r.getBoundingClientRect().bottom > e.clientY) ?? list.at(-1)
  let line = $('drop')
  if (!row || press.moving.has(idOf(row))) { line?.remove(); return }
  const x = shown.rows.find(r => r.id === idOf(row))
  const box = row.getBoundingClientRect()
  const start = row.querySelector('.handle').getBoundingClientRect().left
  const place = e.clientY < box.top + box.height / 2 ? 'Before'
    : (x.parent && !x.collapsed) || e.clientX > start + 34 ? 'Inside' : 'Following'
  press.drop = { id: x.id, place }
  if (!line) { line = el('div', { id: 'drop' }); outline.append(line); outline.style.position = 'relative' }
  const home = outline.getBoundingClientRect()
  const left = start - home.left + (place === 'Inside' ? 30 : 4)
  line.style.left = left + 'px'
  line.style.width = Math.max(40, home.width - left) + 'px'
  line.style.top = (place === 'Before' ? box.top : box.bottom) - home.top - 1 + 'px'
  if (e.clientY < 80) scrollBy(0, -12)
  else if (e.clientY > innerHeight - 40) scrollBy(0, 12)
}

function dragOnBoard(e) {
  const levels = shown.rows.filter(r => press.moving.has(r.id)).map(r => r.level)
  const drop = dropOnBoard(outline, e, row => press.moving.has(idOf(row)), Math.min(...levels) === 0)
  if (!drop) { $('drop')?.remove(); return }
  const id = idOf(drop.row)
  // What goes into a mirror goes to its original.
  press.drop = { id: drop.place === 'Last' ? core.original(state, id) : id, place: drop.place }
  const line = $('drop') ?? el('div', { id: 'drop' }), home = outline.getBoundingClientRect()
  outline.append(line)
  line.style.cssText = `left:${drop.left - home.left + outline.scrollLeft}px;top:${drop.top - home.top}px;width:${drop.width}px;height:${drop.height}px`
  if (e.clientX < home.left + 30) outline.scrollBy(-12, 0)
  else if (e.clientX > home.right - 30) outline.scrollBy(12, 0)
  if (e.clientY < 80) scrollBy(0, -12)
  else if (e.clientY > innerHeight - 40) scrollBy(0, 12)
}

document.addEventListener('click', e => {
  const fold = e.target.closest('.fold')
  if (fold) {
    const id = idOf(fold)
    syncCursor()
    return run(cmd.setCollapsed(id, !shown.rows.find(r => r.id === id).collapsed), { focus: false })
  }
  const box = e.target.closest('button.lead')
  if (box) { const id = idOf(box); syncCursor(); return run(cmd.toggleDone(id, id), { focus: false }) }
  const dots = e.target.closest('.dots')
  if (dots) return rowMenu(idOf(dots), dots)
  if (!e.shiftKey && getSelection().isCollapsed) {
    const link = e.target.closest('.text .link, .shown .link')
    if (link) return void (follow(link.dataset.href) || open(link.dataset.href, '_blank', 'noopener,noreferrer'))
    const tag = e.target.closest('.text .tag')
    if (tag) { $('search').value = shown.query.toLowerCase() === tag.textContent.toLowerCase() ? '' : tag.textContent; return search() }
  }
  if (pane.clicked(e.target)) return
  const act = e.target.closest('#touchbar button')
  if (act) actions[act.dataset.do]()
})
// A code block shows colours or a diagram until somebody writes in it.
document.addEventListener('focusout', e => {
  if (!e.target.matches?.('.note')) return
  const id = idOf(e.target), x = shown.title?.id === id ? shown.title : shown.rows.find(r => r.id === id)
  if (x) drawCode(e.target.parentNode, x)
})
document.addEventListener('click', e => {
  const box = e.target.closest('.shown')
  if (!box) return
  if (e.target.closest('.whole')) return zoom(idOf(box))
  if (reading || !getSelection().isCollapsed || e.target.closest('.link')) return
  const spot = box.querySelector('pre') && (document.caretPositionFromPoint?.(e.clientX, e.clientY) ?? document.caretRangeFromPoint?.(e.clientX, e.clientY))
  const node = spot?.offsetNode ?? spot?.startContainer, pre = node && box.querySelector('pre')
  let at = 0
  if (pre?.contains(node)) { const r = document.createRange(); r.setStart(pre, 0); r.setEnd(node, spot.offset ?? spot.startOffset); at = r.toString().length }
  const piece = e.target.closest('.sheet > *')
  run(cmd.setCursor({ id: idOf(box), field: 'note', pos: piece ? Number(piece.dataset.at) : core.toPoints(box.parentNode.querySelector('.note').value, at) }))
})
document.addEventListener('dragstart', e => { if (e.target.closest?.('#outline, #title')) e.preventDefault() })

$('add').onclick = () => run(cmd.addLast())
$('completed').onclick = actions.hideDone
$('reading').onclick = () => setReading(false)
$('jump').onclick = jumpDialog

// ----- Search -----

let searchWait = 0
function search() {
  clearTimeout(searchWait)
  if ($('search').value === shown.query) return
  run(cmd.search($('search').value), { focus: false })
}
$('search').addEventListener('input', () => {
  suggestTags()
  clearTimeout(searchWait)
  searchWait = setTimeout(search, core.count(state) > 3000 ? 250 : 60)
})
/** On a narrow page the search is behind an icon while it is not used. */
function showSearch() {
  document.body.classList.toggle('searching', document.activeElement === $('search') || $('search').value !== '')
}
$('search').addEventListener('blur', showSearch)
$('find').onclick = actions.search
$('unfind').onclick = () => { $('search').value = ''; search(); $('search').blur(); showSearch() }
$('search').addEventListener('focus', () => {
  showSearch()
  // An item stays visible during a search while it is being edited.
  if (shown.cursor) { state = core.step(state, cmd.setCursor(null)); draw() }
})
function searchKey(e) {
  if (e.key === 'Escape') {
    e.preventDefault()
    $('search').value = ''
    search()
    $('search').blur()
    if (shown.rows.length && !reading) run(cmd.setCursor({ id: shown.rows[0].id, field: 'text', pos: 1e9 }))
  } else if (e.key === 'Enter' || e.key === 'ArrowDown') {
    e.preventDefault()
    search()
    if (reading) return $('search').blur()
    if (shown.rows.length) run(cmd.setCursor({ id: shown.rows[0].id, field: 'text', pos: 1e9 }))
  }
}

// ----- Menus -----

let menuFrom = null
function openMenu(anchor, entries) {
  const menu = $('menu')
  menuFrom = anchor
  menu.replaceChildren(...entries.map(x => {
    if (x === '-') return el('hr')
    if (x instanceof Node) return x
    const b = el(x.href ? 'a' : 'button', x.href ? { href: x.href, target: '_blank', rel: 'noopener' } : { type: 'button' }, x.label)
    b.setAttribute('role', 'menuitem')
    if (x.checked !== undefined) b.classList.toggle('checked', x.checked)
    if (x.checked) b.setAttribute('aria-current', 'true')
    if (x.keys) b.append(el('kbd', { textContent: x.keys }))
    b.onclick = () => { closeMenu(); x.act?.() }
    return b
  }))
  menu.hidden = false
  const a = anchor.getBoundingClientRect(), m = menu.getBoundingClientRect()
  menu.style.left = Math.max(8, Math.min(a.left, innerWidth - m.width - 8)) + 'px'
  menu.style.top = (a.bottom + m.height + 12 > innerHeight ? Math.max(8, a.top - m.height - 4) : a.bottom + 4) + 'px'
  menu.querySelector('button, a')?.focus({ preventScroll: true })
}
function closeMenu() { $('menu').hidden = true; menuFrom = null }
document.addEventListener('keydown', e => {
  const menu = $('menu')
  if (menu.hidden) return
  if (e.key === 'Escape') { e.preventDefault(); e.stopPropagation(); const from = menuFrom; closeMenu(); from?.focus() }
  if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
    if (e.target.tagName === 'SELECT') return
    e.preventDefault()
    const all = [...menu.querySelectorAll('button, a, select')]
    all.at((all.indexOf(document.activeElement) + (e.key === 'ArrowDown' ? 1 : -1)) % all.length).focus()
  }
}, true)

const keys = (win, onMac) => mac ? onMac : win

function rowMenu(id, anchor) {
  const x = shown.rows.find(r => r.id === id)
  if (reading) return openMenu(anchor, [{ label: 'Zoom in', act: () => zoom(id) }, { label: 'Edit the outline', act: () => setReading(false) }])
  const picked = selectedRows(shown)
  const t = picked.has(id) ? target() : [id, id]
  const task = core.taskRows(state).find(r => r.id === id), untimed = !!task && core.isUntimed(state, id)
  openMenu(anchor, [
    { label: x.done ? 'Uncomplete' : 'Complete', keys: keys('Ctrl+Enter', '⌘↩'), act: () => run(cmd.toggleDone(...t)) },
    { label: x.note.length ? 'Edit note' : 'Add note', keys: keys('Shift+Enter', '⇧↩'), act: () => run(cmd.setCursor({ id, field: 'note', pos: 1e9 })) },
    { label: 'Zoom in', keys: keys('Alt+.', '⌘.'), act: () => zoom(id) },
    ...roomy() ? [{ label: 'Open at the side', act: () => openSide(id) }] : [],
    { label: core.isStarred(state, id) ? 'Take the star off' : 'Star', act: () => run(core.timing.toggleStar(id), { focus: false }) },
    '-',
    ...(core.isTimed(state, id) || !shown.timed
      ? [{ label: core.isTimed(state, id) ? 'Stop using as timed tasks' : 'Use as timed tasks', act: () => { const on = !core.isTimed(state, id); run(core.timing.toggleTimed(id)); if (on) zoom(id) } }] : []),
    ...(task && !task.untimed ? [{ label: 'Edit time…', act: () => editTime(id) }, { label: 'Single task or steps', act: () => run(core.timing.toggleSingle(id)) }] : []),
    ...(untimed || (task && !task.untimed) ? [{ label: untimed ? 'Use the timer here' : 'No timer here', act: () => run(core.timing.toggleUntimed(id)) }] : []),
    '-',
    { label: 'Turn into…', act: () => openMenu(anchor, kinds.map(([label, kind]) => ({ label, checked: kind !== 'markdown' && x.kind === kind, act: () => setKind(kind, ...t) }))) },
    { label: core.isBoard(state, id) ? 'Show as a list' : 'Show as a board', act: () => toggleBoard(id) },
    ...shown.board ? [{ label: 'Move left', keys: keys('Alt+Shift+←', '⌃⇧←'), act: () => sideways(false, t) }, { label: 'Move right', keys: keys('Alt+Shift+→', '⌃⇧→'), act: () => sideways(true, t) }] : [],
    { label: 'Move up', keys: keys('Alt+Shift+↑', '⌘⇧↑'), act: () => run(cmd.moveUp(...t)) },
    { label: 'Move down', keys: keys('Alt+Shift+↓', '⌘⇧↓'), act: () => run(cmd.moveDown(...t)) },
    { label: 'Move to…', act: () => { if (!picked.has(id)) run(cmd.setCursor({ id, field: 'text', pos: 0 })); moveDialog() } },
    { label: 'Duplicate', keys: keys('Alt+Shift+D', '⌘⇧D'), act: () => run(cmd.duplicate(...t)) },
    { label: 'Copy link', act: () => { run(cmd.setCursor({ id, field: 'text', pos: 0 })); actions.copyLink() } },
    { label: 'Copy as mirror', keys: keys('Alt+Shift+M', '⌘⇧M'), act: () => { run(cmd.setCursor(picked.has(id) ? shown.cursor : { id, field: 'text', pos: 0 })); actions.copyMirror() } },
    { label: 'Copy as Markdown', act: () => { run(cmd.setCursor(picked.has(id) ? shown.cursor : { id, field: 'text', pos: 0 })); actions.copyMarkdown() } },
    '-',
    { label: 'Delete', keys: keys('Ctrl+Shift+⌫', '⌘⇧⌫'), act: () => run(cmd.delete(...t)) },
  ])
}

$('more').onclick = () => {
  if (!$('menu').hidden) return closeMenu()
  const { on } = drive.status
  const every = el('select', { onchange: () => store.setEvery(Number(every.value)) },
    ...store.choices.map(([label, value]) => el('option', { textContent: label, value, selected: value === store.backup.every })))
  openMenu($('more'), [
    { label: 'Download backup', act: download },
    ...outlines.all.length > 1 ? [{ label: 'Download all outlines', act: () => downloadAll().catch(failed) }] : [],
    ...on && !reading ? [{ label: 'Restore from backup…', act: () => $('file').click() }] : [],
    ...on ? [{ label: 'Download as Markdown', act: downloadMarkdown }] : [],
    el('label', {}, 'Offer a backup', every),
    { label: on ? 'Google Drive…' : 'Connect Google Drive', act: on ? showDrive : connectDrive },
    ...on ? locking.menu() : [],
    { label: 'Clear all data…', act: startClear },
    '-',
    ...on ? [{ label: 'Go to…', keys: keys('Ctrl+J', '⌘J'), act: jumpDialog }, { label: 'Read only', checked: reading, act: () => setReading(!reading) },
    sizeMenu([keys('Ctrl+Shift+,', '⌘⇧,'), keys('Ctrl+Shift+.', '⌘⇧.')]),
    ...roomy() ? [{ label: 'Side by side', checked: side.shown, act: () => side.shown ? side.close() : openSide(null) }] : [],
    ...shown.title && !reading ? [{ label: shown.board ? 'Show as a list' : 'Show as a board', act: () => toggleBoard(shown.title.id) }] : [],
    { label: shown.hideDone ? 'Show done' : 'Hide done', keys: keys('Ctrl+O', '⌘O'), act: actions.hideDone }] : [],
    ...on && !reading ? [{ label: 'Undo', keys: keys('Ctrl+Z', '⌘Z'), act: actions.undo },
    { label: 'Redo', keys: keys('Ctrl+Y', '⌘⇧Z'), act: actions.redo }] : [],
    ...on ? ['-'] : [],
    { label: 'Keyboard shortcuts', keys: keys('Ctrl+/', '⌘/'), act: showHelp },
    { label: `Release notes (${version})`, act: showReleases },
    ...canInstall() ? [{ label: 'Install as an app…', act: install }] : [],
    { label: 'About Bulletproof', href: 'about.html' },
    { label: 'Privacy policy', href: 'privacy.html' },
    { label: 'Source code and license', href: 'https://github.com/vsalmendra/bulletproof' },
    { label: 'Third-party notices', href: 'notices.txt' },
  ])
}

function ask(title, body, buttons) {
  const d = $('dialog')
  d.replaceChildren(el('h2', { textContent: title }), body,
    el('div', { className: 'actions' }, ...buttons.map(([label, act, main]) =>
      el('button', { type: 'button', textContent: label, className: main ? 'main' : '', autofocus: !!main, onclick: () => { d.close(); act?.() } }))))
  d.showModal()
}

function showHelp() {
  const list = [
    ['New item, or split at the cursor', 'Enter'], ['Indent, outdent', 'Tab, Shift+Tab'],
    ['Note', keys('Shift+Enter', '⇧↩')], ['Complete', keys('Ctrl+Enter', '⌘↩')],
    ['Move up or down', keys('Alt+Shift+↑ ↓', '⌘⇧↑ ↓')], ['Collapse, expand', keys('Ctrl+↑ ↓', '⌘↑ ↓')],
    ['On a board: to the next column', keys('Alt+Shift+← →', '⌃⇧← →')],
    ['Zoom in, zoom out', keys('Alt+. Alt+,', '⌘. ⌘,')], ['Home', keys("Ctrl+'", "⌘'")],
    ['Larger text, smaller text', keys('Ctrl+Shift+. ,', '⌘⇧. ,')],
    ['Select items', 'Shift+↑ ↓'], ['Duplicate', keys('Alt+Shift+D', '⌘⇧D')],
    ['Delete', keys('Ctrl+Shift+Backspace', '⌘⇧⌫')], ['Search', 'Esc'], ['Go to an item, starred items', keys('Ctrl+J', '⌘J')], ['Choose a command', '/'],
    ['Search: one of two words', 'milk OR bread'], ['Search: without a word', '-milk'], ['Search: exact words', '"fresh milk"'],
    ['Search: completed, with a note', 'is:complete, has:note'], ['Search: somewhere under an item', 'shop > milk'],
    ['Bold, italic, underline', keys('Ctrl+B, I, U', '⌘B, I, U')], ['Strikethrough, code', keys('Ctrl+Shift+X, C', '⌘⇧X, C')],
    ['Highlight', keys('Ctrl+Shift+H', '⌘⇧H')], ['Link', keys('Ctrl+K', '⌘K')], ['Tag, person', '#, @'],
    ['Copy as mirror', keys('Alt+Shift+M', '⌘⇧M')], ['Mirror of an item', '(( and its text'], ['Link to an item', '[[ and its text'], ['Paste as it is', keys('Ctrl+Shift+V', '⌘⇧V')], ['Mirror by dragging', keys('Alt', '⌥') + ' + drag'],
    ['Track time, or stop', 'Space (when not typing)'], ['Interruption', 'I (when not typing)'],
    ['Show or hide completed', keys('Ctrl+O', '⌘O')], ['Undo, redo', keys('Ctrl+Z, Ctrl+Y', '⌘Z, ⌘⇧Z')],
  ]
  ask('Keyboard shortcuts', el('dl', {}, ...list.flatMap(([a, b]) => [el('dt', { textContent: a }), el('dd', { textContent: b })])), [['Close', null, true]])
}

function showReleases() {
  const day = date => new Date(`${date}T00:00`).toLocaleDateString('en', { year: 'numeric', month: 'long', day: 'numeric' })
  // The list scrolls by itself, so that it begins at the top while Close has the focus.
  ask('Release notes', el('div', { className: 'releases', tabIndex: 0 }, ...releases.flatMap(r => [
    el('h3', {}, r.version, el('small', { textContent: day(r.date) })),
    el('ul', {}, ...r.notes.map(n => el('li', { textContent: n }))),
  ])), [['Close', null, true]])
}

// ----- Backup and restore -----

function saveFile(name, data) {
  const url = URL.createObjectURL(data instanceof Blob ? data : new Blob([data], { type: name.endsWith('.json') ? 'application/json' : name.endsWith('.md') ? 'text/markdown' : 'text/x-opml' }))
  el('a', { href: url, download: name }).click()
  setTimeout(() => URL.revokeObjectURL(url), 10000)
}

const today = () => { const d = new Date(); return [d.getFullYear(), d.getMonth() + 1, d.getDate()].map(n => String(n).padStart(2, '0')).join('-') }
function download() {
  if (!drive.sealed) return saveBackup()
  askKind('Download backup', 'The encrypted file opens only in this app, with the password that the outline has now, or its recovery code.',
    sealed => sealed ? saveBackup(true) : proved(() => saveBackup()))
}
/** Asks who it is before this outline is written in readable form. */
const proved = done => locking.confirmReadable([{ name: outlines.current.name, about: drive.about }], done).catch(failed)
/** Saves the page that is open, or the whole outline. */
function downloadMarkdown() {
  const name = shown.title ? nameOf(shown.title).replace(/[\\/:*?"<>|\u0000-\u001f]/g, ' ').trim().slice(0, 80) : ''
  const save = () => saveFile(`${name || `bulletproof-${today()}`}.md`, core.pageMarkdown(state))
  if (!drive.sealed) return save()
  ask('Download as Markdown', el('p', { textContent: 'The file is not encrypted. Anyone who gets it can read it.' }), [['Cancel', null], ['Download', () => proved(save), true]])
}
/** Asks whether a download is encrypted. `done(sealed)` gets the answer. */
function askKind(title, text, done, cancel) {
  ask(title, el('div', {}, el('p', { textContent: text }), el('p', { textContent: 'Anyone who gets the readable file can read it, also in other outliners. Keep it in a safe place.' })),
    [['Cancel', cancel], ['Readable', () => done(false)], ['Encrypted', () => done(true), true]])
}
function saveBackup(sealed = false) {
  if (sealed) saveFile(`bulletproof-${today()} (encrypted).json`, sealBackup(makeVault(drive.about, openKeys.of(drive.about.id)), core.save(state)))
  else saveFile(`bulletproof-${today()}.opml`, core.save(state))
  store.backedUp()
  offerBackup()
}

$('file').onchange = async () => {
  const file = $('file').files[0]
  $('file').value = ''
  if (!file) return
  const text = await file.text().catch(() => ''), sealed = findSealed(text)
  if (sealed) locking.openBackup(sealed, file.name, inside => restore(file.name, inside, true))
  else restore(file.name, text)
}
function restore(name, text, sealed = false) {
  let r
  try { r = core.readBackup(text) } catch (error) { console.error(error); r = { error: 'The file could not be read.' } }
  if (r.error) return ask('This file cannot be restored', el('p', { textContent: `${r.error} Your outline has not changed.` }), [['Close', null, true]])
  const n = r.items.length
  const items = k => `${k.toLocaleString()} ${k === 1 ? 'item' : 'items'}`
  ask('Restore this backup?',
    el('div', {}, el('p', { textContent: `“${name}” has ${items(n)}. It replaces everything you have now (${items(core.count(state))}). You can undo this until you close the page.` }),
      sealed && !drive.sealed && el('p', { className: 'warning', textContent: 'The backup is encrypted, but this outline is not. What is in the backup is stored in readable form here and on Google Drive.' })),
    [['Cancel'], ['Restore', () => run(cmd.replace(r.items), { focus: false }), true]])
}

const notices = new Map()
function notice(id, text, buttons) {
  if (notices.get(id)?.text === text) return
  clearNotice(id)
  const box = el('div', { className: 'notice' }, el('p', { textContent: text }),
    ...buttons.map(([label, act]) => el('button', { type: 'button', textContent: label, onclick: () => { clearNotice(id); act() } })))
  notices.set(id, { text, box })
  $('notices').append(box)
}
function clearNotice(id) { notices.get(id)?.box.remove(); notices.delete(id) }

// ----- Google Drive -----

const drive = makeSync(store.drive, () => store.flush(), showDriveState, (vault, state) => store.convert(vault, state))
const locking = makeLocking({
  ask, notice, download: () => saveBackup(), convert: (vault, state) => store.convert(vault, state),
  /** Whether something runs that stops when the outline is closed. */
  timing: () => !!(pane.now()?.session || pane.now()?.timing),
  /** Closes the outline, in all tabs. */
  async lock() {
    syncCursor()
    await leave()
    if (!store.safe) return failed(new Error('The browser could not store your last changes. Download the outline before you lock it.'))
    openKeys.lock()
    location.reload()
  },
}, drive)
openKeys.onLock = () => { if (drive.sealed) leave().finally(() => location.reload()) }
// Another tab changed the encryption, and this one cannot go on.
store.onClosed = () => location.reload()
store.onStored = drive.soon

const blank = () => core.isBlank(state)

function connectDrive() {
  clearNotice('reconnect')
  drive.connect().then(() => { clearNotice('drive'); showDriveState() }, e => {
    if (!e.kind) console.error(e)
    clearNotice('reconnect')
    notice('drive', `${e.message} Your changes are still saved in this browser.`, [['Try again', connectDrive], ['Close', showDriveState]])
  })
}

const LATER = 'bulletproof.later' // when the reminder to reconnect may show again
const RETRY = 10 * 60000 // between two tries to reconnect without a click
let tried = 0, trying = false, blocked = false
/** Reconnects without a click when the page is opened again. That needs a window
    of Google, which closes by itself, so it only works where the browser allows
    pop-ups. If it does not work, the reminder shows. */
async function reconnect() {
  if (atSide) return
  const { on, state, account, at } = drive.status
  if (!on || state !== 'sign-in' || !account || !at || document.hidden || !navigator.onLine || trying || Date.now() - tried < RETRY) return
  trying = true
  tried = Date.now()
  try { await drive.connect() } catch (e) {
    if (!e.kind) console.error(e)
    blocked = !!e.blocked
  } finally { trying = false }
  showDriveState()
}
document.addEventListener('visibilitychange', reconnect)

/** Reminds of an approval that has ended, so that it is not forgotten. */
function remind() {
  const { on, state, at, waiting } = drive.status
  if (!on || state !== 'sign-in' || !at) return clearNotice('reconnect')
  if (trying || notices.has('drive') || Date.now() < Number(localStorage.getItem(LATER))) return clearNotice('reconnect')
  notice('reconnect', `Google Drive is disconnected. ${waiting ? 'Your new changes are only in this browser until you reconnect.' : 'What you write now stays in this browser until you reconnect.'}${
    blocked ? ' Allow pop-ups for this site in your browser, and this happens by itself.' : ''}`,
  [['Reconnect', connectDrive], ['Later', () => { localStorage.setItem(LATER, Date.now() + 3600000) }]])
}
setInterval(() => { if (!clearing) remind() }, 60000)
/** Shows on the cloud how this browser compares with Google Drive. The check
    mark only shows when everything that was written here is there. */
function showMark() {
  const { on, state, message, at, waiting } = drive.status, button = $('drive')
  if (!on) return
  const waits = waiting || !store.clean
  const time = at ? new Date(at).toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' }) : ''
  const problem = {
    'sign-in': 'Google Drive needs your approval again.', offline: 'Google Drive cannot be reached.',
    problem: `Google Drive: ${message}`, gone: 'The folder of this outline was deleted from Google Drive.',
    locked: message, readable: message, old: message,
  }[state]
  button.dataset.mark = waits ? 'dots' : { saved: 'check', offline: 'away', busy: '' }[state] ?? (problem ? 'alert' : '')
  button.title = problem ? `${problem} ${waits ? 'New changes are saved in this browser, and wait to be saved there.' : 'There are no new changes in this browser.'}`
    : waits ? 'New changes are waiting to be saved to Google Drive.'
    : state === 'saved' ? `Saved to Google Drive at ${time}` : 'Google Drive'
  button.setAttribute('aria-label', button.title)
}
store.onClean = showMark

let clearing = false // the page is about to be loaded again
function showDriveState() {
  if (clearing) return
  if (!outlines.current) return location.reload() // another tab deleted it
  const { on, state, at } = drive.status, button = $('drive')
  nameButton.textContent = outlines.current.name
  const waiting = outlines.all.filter(e => e.id !== outlines.mine && e.folder && statusOf(e.id).waiting)
  nameButton.classList.toggle('waits', waiting.length > 0)
  nameButton.title = waiting.length ? `Outlines. Not on Google Drive yet: ${quoted(waiting)}` : 'Outlines'
  button.hidden = !on
  showGate(!on)
  if (!on) return
  const text = { 'sign-in': 'Reconnect', offline: 'Offline', problem: 'Not saved', gone: 'Deleted', locked: 'Locked', readable: 'Not saved', old: 'Not saved' }[state] ?? ''
  $('drivetext').textContent = text
  button.classList.toggle('warn', ['sign-in', 'problem', 'gone', 'locked', 'readable', 'old'].includes(state))
  showMark()
  if (state === 'gone') {
    notice('gone', `The folder of “${outlines.current.name}” was deleted from Google Drive. What is here is the copy in this browser, and changes are not saved to Google Drive.`,
      [['Save it to Google Drive again', () => drive.saveAgain().catch(failed)], ['Download it', () => { download(); showDriveState() }], ['Delete it here too', deleteHere]])
  } else clearNotice('gone')
  if (state === 'locked') notice('locked', 'This outline is encrypted on Google Drive. Unlock it to go on saving there.', [['Unlock', () => locking.unlock().catch(failed)]])
  else if (state === 'readable') notice('locked', 'Encryption was turned off for this outline on Google Drive. Until you agree, changes are only saved in this browser.', [['Look at this', locking.acceptReadable]])
  else clearNotice('locked')
  if (state === 'old') {
    notice('old', `Google Drive has an older state of “${outlines.current.name}” than this browser. Files there were deleted, or old ones were put back. Nothing is missing here. If you did not do that, check who can use your Google account.`,
      [['Save it there again', () => drive.repair().catch(failed)], ['Download it', () => { download(); showDriveState() }]])
  } else clearNotice('old')
  if (state === 'sign-in' && !at && !outlines.current.make && blank()) {
    notice('empty', 'This outline has not been read from Google Drive yet.', [['Reconnect', connectDrive]])
  } else clearNotice('empty')
  if (state === 'saved') { clearNotice('drive'); offerBackup(); locking.offer() }
  remind()
}
$('drive').onclick = () => drive.status.state === 'sign-in' ? connectDrive() : showDrive()

/** Before an outline has a place on Google Drive, it can be read and
    downloaded, and not changed. */
let gated = false
function showGate(on) {
  if (gated === on) return
  gated = on
  const gate = $('gate')
  gate.hidden = !on
  for (const id of ['title', 'outline', 'add', 'searchbox', 'jump', 'days', 'clock', 'completed', 'touchbar']) $(id).inert = on
  document.body.classList.toggle('gated', on)
  document.body.classList.toggle('blank', on && blank())
  if (!on) { gate.replaceChildren(); return startWriting() }
  gate.replaceChildren(
    el('img', { className: 'name', src: 'name.svg', alt: '' }),
    el('h1', { textContent: blank() ? 'Welcome to Bulletproof' : 'Connect your Google Drive' }),
    el('p', { textContent: 'Your outlines are saved in your own Google Drive, each in a folder of its own. A copy stays in this browser, so you can go on without a connection.' }),
    ...blank() ? [] : [el('p', { textContent: 'The outline below is safe in this browser. Connect to go on writing, and it is saved to your Drive too.' })],
    el('p', { textContent: 'The app can only see the files that it makes itself, and there is no server in between. Google gives access for an hour at a time. After that, the app reminds you to reconnect.' }),
    el('p', {}, 'The app comes without any guarantee, so download a backup now and then. ', el('a', { href: 'about.html#warranty', textContent: 'No warranty' })),
    el('div', { className: 'actions' },
      el('button', { type: 'button', className: 'main', textContent: 'Connect Google Drive', onclick: connectDrive }),
      ...blank() ? [] : [el('button', { type: 'button', textContent: 'Download it', onclick: download })]),
    el('p', { className: 'links' }, el('a', { href: 'about.html', textContent: 'About Bulletproof' }), el('a', { href: 'privacy.html', textContent: 'Privacy policy' })))
}

function showDrive() {
  const { account, state } = drive.status, url = drive.folder
  ask('Google Drive', el('div', {},
    el('p', { textContent: `${$('drive').title.replace(/\.$/, '')}${account ? ` (${account})` : ''}.` }),
    url && el('p', {}, el('a', { href: url, target: '_blank', rel: 'noopener', textContent: 'Open the folder' })),
    el('p', { textContent: 'Do not change the files there. Those that are no longer needed are removed after 30 days.' }),
    el('p', {}, el('a', { href: 'about.html#google', textContent: 'Protect your Google account' }))),
  [state === 'sign-in' ? ['Reconnect', connectDrive] : ['Save now', () => drive.sync()], ['Close', null, true]])
}

// ----- Outlines -----

const failed = e => {
  if (!e.kind) console.error(e)
  notice('drive', e.message, [['Close', () => {}]])
}

/** Shows another outline. */
async function openOutline(id) {
  if (id === outlines.mine) return
  syncCursor()
  // What is not on Google Drive in time is sent later, from any outline.
  await leave()
  if (statusOf(outlines.mine).waiting) await Promise.race([drive.sync(), new Promise(yes => setTimeout(yes, 3000))])
  if (outlines.current && !store.safe) return ask('This outline is not saved', el('p', { textContent: 'The browser could not store your last changes. Download the outline before you open another one.' }), [['Download it', download], ['Close', null, true]])
  outlines.open(id)
  location.reload()
}

function showOutlines() {
  const all = outlines.all, on = drive.status.on, several = new Set(all.map(e => e.account)).size > 1
  openMenu(nameButton, [
    ...all.map(e => {
      const more = [several && e.account, statusOf(e.id).waiting && e.id !== outlines.mine && 'not on Google Drive yet'].filter(Boolean).join(', ')
      return { label: e.name, keys: more, checked: e.id === outlines.mine, act: () => openOutline(e.id) }
    }),
    ...on ? ['-',
      { label: 'New outline…', act: askNew },
      { label: 'Rename…', act: askRename },
      ...all.length > 1 ? [{ label: 'Delete…', act: askDelete }] : [],
      '-',
      { label: 'Add outlines of another account…', act: () => addAccount().catch(failed) }] : [],
  ])
  // Other devices may have made more.
  const known = JSON.stringify(all), accounts = [...new Set(all.map(e => e.account))].filter(a => tokens.of(a))
  Promise.all(accounts.map(findOutlines)).then(() => {
    if (menuFrom === nameButton && JSON.stringify(outlines.all) !== known) showOutlines()
    showDriveState()
  }, () => {})
}

const field = (label, input) => el('label', { className: 'field' }, el('span', { textContent: label }), input)
/** The first of the buttons that the user can press with Enter in `input`. */
const withEnter = input => { input.onkeydown = e => { if (e.key === 'Enter' && !e.isComposing) { e.preventDefault(); $('dialog').querySelector('.main').click() } }; return input }

function askNew() {
  const accounts = [...new Set(outlines.all.map(e => e.account).filter(Boolean))]
  const name = withEnter(el('input', { type: 'text', maxLength: 100, placeholder: 'Work' }))
  const where = el('select', {}, ...accounts.map(a => el('option', { textContent: a, value: a, selected: a === outlines.current.account })),
    el('option', { textContent: 'Another account…', value: '' }))
  ask('New outline', el('div', {}, field('Name', name), field('Google account', where)),
    [['Cancel'], ['Create', () => createOutline(name.value.trim() || 'New outline', where.value).catch(failed), true]])
  name.focus()
}
async function createOutline(name, wanted) {
  const account = tokens.of(wanted) ? wanted : await getAccess(wanted)
  if (wanted && account !== wanted) throw Object.assign(new Error(`You chose ${account} and not ${wanted}, so nothing was created.`), { kind: 'account' })
  await findOutlines(account)
  await openOutline(await newOutline(name, account))
}
async function addAccount() {
  const account = await getAccess(''), known = new Set(outlines.all.map(e => e.id)), n = await findOutlines(account)
  const added = outlines.all.filter(e => !known.has(e.id))
  if (added.length) return showOutlines()
  ask(n ? 'Nothing new' : 'No outlines yet', el('p', { textContent: n ? `All outlines of ${account} are in the list already.` : `There are no outlines in the Google Drive of ${account}.` }),
    n ? [['Close', null, true]] : [['Close'], ['New outline', () => createOutline('New outline', account).catch(failed), true]])
}

function askRename() {
  const name = withEnter(el('input', { type: 'text', maxLength: 100, value: outlines.current.name }))
  ask('Rename this outline', el('div', {}, field('Name', name), el('p', { textContent: 'Its folder on Google Drive gets the new name too.' })),
    [['Cancel'], ['Rename', () => {
      if (!name.value.trim()) return
      outlines.change(outlines.mine, { name: name.value.trim(), renamed: true })
      showDriveState()
      drive.sync()
    }, true]])
  name.select()
}

function askDelete() {
  const { name, account } = outlines.current
  ask(`Delete “${name}”?`, el('p', { textContent: `Its folder goes to the trash in the Google Drive of ${account}, where you can restore it for 30 days. The copy in this browser is deleted for good. Other devices ask before they delete theirs.` }),
    [['Cancel', null, true], ['Download it', download], ['Delete', () => deleteOutline().catch(failed)]])
}
async function deleteOutline() {
  const { account } = outlines.current
  if (!tokens.of(account) && await getAccess(account) !== account) throw Object.assign(new Error(`This outline is in the Google Drive of ${account}. Nothing was deleted.`), { kind: 'account' })
  await trashOutline(outlines.mine)
  await removeHere()
}
function deleteHere() {
  ask(`Delete the copy of “${outlines.current.name}”?`, el('p', { textContent: 'It is not on Google Drive, so this cannot be undone. Download it first if you want to keep it.' }),
    [['Cancel', showDriveState, true], ['Download it', () => { download(); showDriveState() }], ['Delete', () => removeHere().catch(failed)]])
}
async function removeHere() {
  clearing = true
  await forget(outlines.mine)
  const next = outlines.all[0]
  if (next) outlines.open(next.id)
  location.reload()
}

outlines.onChange(showDriveState)

// ----- All data -----

/** Asks Google for access to each account of the list that has none, and calls
    `done` then. Every window of Google needs a click of its own. */
function withAccess(list, why, done) {
  const account = list.find(a => !tokens.of(a))
  if (!account) return done().catch(failed)
  ask('Google has to approve this', el('p', { textContent: `${why} For that, the app needs access to the Google Drive of ${account}.` }), [['Cancel'], ['Continue', async () => {
    try {
      const got = await getAccess(account)
      if (got !== account) throw Object.assign(new Error(`You chose ${got} and not ${account}. Nothing was changed.`), { kind: 'account' })
      withAccess(list, why, done)
    } catch (e) { failed(e) }
  }, true]])
}

const quoted = list => list.map(e => `“${e.name}”`).join(', ')
/** Asks whether the encrypted outlines stay encrypted, if there are any, and
    downloads every outline. Gives whether all were there. */
async function downloadAll() {
  const secret = await encrypted(), rest = outlines.all.filter(e => !secret.some(s => s.id === e.id))
  if (!secret.length) return saveAll()
  return new Promise((yes, no) => askKind('Download all outlines',
    `Encrypted files open only in this app, with the password that each outline has now, or its recovery code.${rest.length ? ` ${quoted(rest)} ${rest.length > 1 ? 'are' : 'is'} not encrypted, and stay${rest.length > 1 ? '' : 's'} readable.` : ''}`,
    sealed => {
      const save = () => saveAll(sealed).then(yes, no)
      if (sealed) save()
      else locking.confirmReadable(secret.filter(s => s.open), save, () => yes(false)).catch(no)
    }, () => yes(false)))
}
/** One file as it is, and several in a zip file. */
async function saveAll(sealed = false) {
  await store.flush()
  const { files, missing, locked } = await collect(() => state, sealed)
  if (files.length === 1) saveFile(files[0].name, files[0].text)
  else if (files.length) saveFile(`bulletproof-${today()}.zip`, zip(files))
  if (outlines.current) store.backedUp()
  if (locked.length) {
    failed(Object.assign(new Error(`${quoted(locked)} ${locked.length > 1 ? 'are' : 'is'} locked, so the download is not complete. Open ${locked.length > 1 ? 'them' : 'it'} once, and download again.`), { kind: 'locked' }))
    return false
  }
  if (!missing.length) return true
  const list = [...new Set(missing.map(e => e.account))].filter(a => !tokens.of(a))
  if (list.length) withAccess(list, `${quoted(missing)} ${missing.length > 1 ? 'are' : 'is'} not in this browser yet, so the download is not complete.`, () => saveAll(sealed))
  else failed(Object.assign(new Error(`${quoted(missing)} could not be read, so the download is not complete.`), { kind: 'other' }))
  return false
}

async function startClear() {
  await store.flush()
  if (statusOf(outlines.mine).waiting && drive.status.state !== 'sign-in') await Promise.race([drive.sync(), new Promise(yes => setTimeout(yes, 3000))])
  askClear()
}
function askClear(drive = false, saved = false) {
  const all = outlines.all, only = all.filter(e => e.folder ? statusOf(e.id).waiting || statusOf(e.id).state === 'gone' || e.make : e.id !== outlines.mine || !blank())
  const option = (value, label, text) => el('label', { className: 'option' }, el('input', { type: 'radio', name: 'where', value, checked: drive === (value === 'drive') }),
    el('span', {}, el('strong', { textContent: label }), el('span', { textContent: text })))
  const here = option('here', 'Only in this browser', all.some(e => e.folder)
    ? 'Your outlines stay in Google Drive, and are here again when you connect.' : 'There is no copy anywhere else.')
  const both = option('drive', 'In this browser and in Google Drive', 'The folders of all your outlines go to the trash of Google Drive, where you can restore them for 30 days. Other devices ask before they delete their copy.')
  const isDrive = () => both.querySelector('input').checked
  ask('Clear all data', el('div', {},
    el('p', { textContent: `This removes your ${all.length > 1 ? `${all.length} outlines` : 'outline'}, settings and undo history from this browser.` }),
    here, accounts().length > 0 && both,
    only.length > 0 && !saved && el('p', { className: 'warning', textContent: `Not all of ${quoted(only)} is on Google Drive. Download everything first, or those changes are lost.` }),
    saved && el('p', { textContent: 'Your outlines were downloaded. Check that you have the file before you go on.' })),
  [['Cancel', null, true],
    ['Download everything', () => downloadAll().then(all => { if (all) askClear(isDrive(), true) }).catch(failed)],
    ['Clear', () => isDrive() ? withAccess(accounts(), 'Your outlines are deleted from Google Drive too.', confirmTrash) : confirmHere(saved ? [] : only)]])
}

function confirmHere(only) {
  ask('Clear this browser?', el('p', { textContent: only.length ? `Changes in ${quoted(only)} are nowhere else and are lost for good.` : 'This cannot be undone.' }),
    [['Cancel', null, true], ['Clear this browser', () => clearHere().catch(failed)]])
}
async function confirmTrash() {
  const folders = await foldersIn(accounts())
  ask('Delete everything?', el('div', {},
    folders.length ? el('p', { textContent: 'These folders go to the trash of Google Drive, and everything in this browser is deleted for good:' }) : el('p', { textContent: 'There are no outlines in Google Drive. Everything in this browser is deleted for good.' }),
    el('ul', {}, ...folders.map(f => el('li', { textContent: `${f.name} (${f.account})` })))),
  [['Cancel', null, true], ['Delete everything', async () => {
    try { await trashAll(folders) } catch (e) {
      return failed(Object.assign(new Error(`${e.message} Not all folders are in the trash, and this browser still has everything.`), { kind: e.kind }))
    }
    await clearHere().catch(failed)
  }]])
}
async function clearHere() {
  clearing = true
  side.close()
  await clearBrowser()
  location.replace(location.pathname)
}

// ----- Reminders -----

function offerBackup() {
  if (atSide || gated || drive.recent || !store.backupDue()) return clearNotice('backup')
  const { at } = drive.status
  notice('backup', `${at ? `This outline was last saved to Google Drive on ${new Date(at).toLocaleDateString()}` : 'This outline is not saved on Google Drive yet'}. Newer changes are only in this browser.`,
  [['Download backup', download], ['Later', () => { store.decline(); offerBackup() }]])
}
setInterval(offerBackup, 60000)
document.addEventListener('visibilitychange', () => { if (!document.hidden) offerBackup() })

store.onFail = failed => failed
  ? notice('storage', 'Your changes are not being saved, because the browser storage is full or blocked. Download a backup now.', [['Download backup', download]])
  : clearNotice('storage')
if (store.failed) store.onFail(true)
// Another tab changed the outline, and the items have new numbers. `again`
// gives the new number of an item, which is how the page and the cursor find
// their place.
store.busy = () => ($('dialog').open && !locking.working) || !$('menu').hidden || suggest.open || composing || !!press
store.onOther = (other, again) => {
  const focused = document.activeElement?.closest('#outline, #title')
  if (focused) syncCursor()
  const key = k => {
    const ids = String(k).split('.').map(id => again(Number(id)))
    return ids.includes(null) ? null : asKey(ids.join('.'))
  }
  const zoomed = core.zoomOf(state), zoom = zoomed === null ? null : again(zoomed), c = core.getCursor(state)
  let next = shown.hideDone ? core.step(other, cmd.toggleHideDone()) : other
  if (zoom !== null) next = core.step(next, cmd.zoomTo(zoom))
  if (shown.query) next = core.step(next, cmd.search(shown.query))
  if (c) {
    const at = 'anchor' in c ? { anchor: key(c.anchor), head: key(c.head) } : { ...c, id: key(c.id) }
    if (!Object.values(at).includes(null)) next = core.step(next, cmd.setCursor(at))
  }
  state = next
  for (const row of rows.values()) row.remove()
  rows.clear()
  history.replaceState(spot(core.zoomOf(state)), '')
  draw()
  if (focused) placeCursor()
}
// A tab that was open since before an update still stored the outline in the
// old place.
store.onLate = () => {
  const late = store.late()
  if (late) notice('late', 'Another tab with an older version of this page changed the outline, and those changes are not here. Download them, then reload that tab.',
    [['Download them', () => { saveFile('bulletproof-other-tab.opml', late.text); late.forget() }], ['Discard them', late.forget]])
}
store.onLate()

// Another tab noted that time is passing.
store.onSeen = at => { state = core.step(state, core.timing.here(), at) }

// ----- Time tracking -----

const wall = (t = Date.now()) => Math.floor(t / 1000) - new Date(t).getTimezoneOffset() * 60

const around = {
  get state() { return state },
  get rows() { return rows },
  get shown() { return shown },
  get owner() { return store.owner },
  wall,
  run(c, options) { run(c, { focus: false, ...options }) },
  zoom,
  editTime,
  editStart,
  entry,
  today: () => Math.floor(wall() / 86400),
  // One pane is open at a time.
  opened() { calendar.set(false) },
  /** After going somewhere from a pane that covers the page. */
  went() { if (narrow()) closePanes() },
  get calendarOpen() { return calendar.open },
  get reading() { return reading },
  /** Asks for more time for a task, also while the pane is closed. */
  askMore(task, more, stop) {
    if (!task) return clearNotice('more')
    clearNotice('overrun')
    notice('more', `The time for “${task.name.trim() || 'Untitled'}” is over. Do you need more?`,
      [['5 more minutes', () => more(5)], ['10 more minutes', () => more(10)], ['Stop', stop]])
  },
}
const calendar = makeCalendar(around)
const reminders = makeReminders({
  get state() { return state },
  get rows() { return rows },
  get owner() { return store.owner },
  get sealed() { return drive.sealed },
  wall, notice, clearNotice, show: showItem,
})
const pane = makePane(around)
function closePanes() { calendar.set(false); pane.close(); pane.draw() }
$('shade').onclick = closePanes
$('days').onclick = () => {
  const open = !calendar.open
  if (open) pane.close()
  calendar.set(open)
  pane.draw()
}

/** Lets the person correct the time spent on a task, and say how long it should take. */
function editTime(id) {
  const task = core.taskRows(state).find(r => r.id === id)
  if (!task) return
  const field = (label, value, max, extra) => el('input', { type: 'number', min: 0, max, step: 1, value, ariaLabel: label, ...extra })
  const n = input => Math.max(0, Math.round(input.valueAsNumber) || 0)
  const s = Math.floor(task.ms / 1000)
  const spent = [field('Hours', Math.floor(s / 3600), 999), field('Minutes', Math.floor(s / 60) % 60, 59), field('Seconds', s % 60, 59)]
  const allotted = field('Allotted minutes', task.allotted, 6000, { min: 1 })
  const under = Math.floor(task.under / 1000)
  const body = el('div', { className: 'times' },
    task.leaf ? el('label', {}, 'Allotted', el('span', {}, allotted, ' min')) : null,
    el('div', {}, 'Spent', el('span', {}, spent[0], ' h ', spent[1], ' min ', spent[2], ' s')),
    el('p', { className: 'hint', textContent: (under ? `The items under it already have ${core.units(under * 1000)}, so it cannot be less. ` : '')
      + 'This does not change the sessions and the time tracked for the project.' }))
  const save = () => {
    // A field that was not touched must not take back time counted meanwhile.
    const total = n(spent[0]) * 3600 + n(spent[1]) * 60 + n(spent[2])
    if (total !== s) run(core.timing.setTime(id, total * 1000), { focus: false })
    if (task.leaf && allotted.value !== String(task.allotted)) run(core.timing.setAllotted(id, n(allotted) === 10 ? 0 : n(allotted)), { focus: false })
  }
  body.onkeydown = e => { if (e.key === 'Enter') { e.preventDefault(); e.stopPropagation(); $('dialog').close(); save() } }
  ask('Time of this task', body, [['Cancel'], ['Save', save, true]])
  const first = task.leaf ? allotted : spent[1]
  first.focus()
  first.select()
}

/** Lets the person correct when the tracking that is going on began. */
function editStart() {
  const t = pane.now().tracking
  if (!t) return
  const day = el('input', { type: 'date', value: core.dayText(t.start), max: core.dayText(wall()), ariaLabel: 'Day' })
  const time = el('input', { type: 'time', value: core.clockText(t.start), ariaLabel: 'Time' })
  const hint = el('p', { className: 'hint', role: 'status' })
  const same = Math.floor(t.start / 60) * 60
  const chosen = () => { const n = Date.parse(`${day.value}T${time.value}:00Z`) / 1000; return n >= 0 ? n : null }
  const when = at => `${core.dayText(at) === core.dayText(wall()) ? '' : `${core.dayText(at)} `}${core.clockText(at)}`
  /** Says what the chosen time means, and whether it is possible. */
  const check = () => {
    const from = chosen(), p = from === null ? null : core.planStart(state, from, wall())
    const bad = !p ? 'Choose a day and a time.' : p.future ? 'That is in the future.'
      : ''
    $('dialog').querySelector('.main').disabled = !!bad
    if (bad) hint.replaceChildren(bad)
    else if (p.clash) {
      const { name, start, end } = p.clash
      hint.replaceChildren(`${name || 'Another entry'} was tracked from ${when(start)} to ${when(end)}. The time in both counts twice in the report. `)
      if (end <= wall()) {
        hint.append(el('button', { type: 'button', className: 'link', textContent: `Begin at ${when(end)}`, onclick: () => {
          day.value = core.dayText(end)
          time.value = core.clockText(end)
          check()
        } }))
      }
    } else hint.replaceChildren(`${core.units(Math.max(0, wall() - (from === same ? t.start : p.start)) * 1000)} until now.`)
    return !bad
  }
  const save = () => { if (check() && chosen() !== same) run(core.timing.startAt(chosen(), wall()), { focus: false }) }
  const body = el('div', { className: 'times' }, el('div', {}, 'Began', el('span', {}, day, ' ', time)), hint)
  body.oninput = check
  body.onkeydown = e => {
    if (e.key !== 'Enter' || e.target.tagName !== 'INPUT') return
    e.preventDefault()
    e.stopPropagation()
    if (check()) { $('dialog').close(); save() }
  }
  ask(`Tracking ${t.name || 'Untitled'}`, body, [['Cancel'], ['Save', save, true]])
  check()
  time.focus()
}

// What is being timed is in the outline, with the moments when it began and
// when the page was last open. The page only notes that time passes. Tracking
// goes on while the page is closed or the computer sleeps, but a session and
// the time on a task end.
// After a long time the person can choose to leave that time out.
const AWAY = 5 * 60000
const CLOSED = 60000

/** Notes that time passes. A session and the time on a task end if the page was last open longer ago than `gap`. */
function pass(gap) {
  const now = Date.now(), seen = core.lastSeen(state)
  const next = core.step(state, core.timing.tock(gap, wall(now)), now)
  if (next === state) return
  state = next
  store.changed()
  const { timing, task } = pane.now()
  if (timing && task && core.isOverrun(state, task.id)) {
    draw()
    notice('overrun', `The time on “${task.name.trim() || 'Untitled'}” was stopped, because it was over and nobody answered.`,
      [['Start again', () => run(core.timing.work(timing.id, task.id), { focus: false })], ['Close', () => {}]])
  }
  if (seen === null || now - seen <= gap) return
  draw()
  if (now - seen > AWAY && core.panel(state, wall(now)).tracking) wasAway(seen)
}

/** Runs every second. */
function beat() {
  if (store.owner) pass(AWAY)
  pane.tick()
  reminders.check()
  locking.check()
}

function wasAway(since) {
  const at = wall(since)
  const day = core.dayText(at) === core.dayText(wall()) ? '' : core.dayText(at) + ' '
  notice('away', `Tracking went on while you were away since ${day}${core.clockText(at)}.`, [
    [`Stop at ${core.clockText(at)}`, () => run(core.timing.pause(at), { focus: false })],
    ['Keep the time', () => {}],
  ])
}

/** Makes this the tab that notes the time. */
function own() {
  store.owner = true
  const old = store.oldTimer()
  if (old) {
    state = core.takeOver(state, old.last, old.pending)
    store.changed()
  }
  pass(CLOSED)
  if (old) store.dropOldTimer()
  draw()
}

/** Saves everything, because the page may be closed next. */
function leave() {
  const now = Date.now(), seen = core.lastSeen(state)
  if (store.owner && seen !== null && now - seen >= 1000 && now - seen <= AWAY) {
    state = core.step(state, core.timing.here(), now)
    store.changed()
  }
  return store.leave()
}
addEventListener('pagehide', leave)
document.addEventListener('visibilitychange', () => { if (document.hidden) leave() })

// ----- New versions of the page -----

// Items are numbered by position after they are loaded.
const inOrder = key => key === null ? null : String(key).split('.').map(id => core.indexOf(state, id)).join('.')
const asKey = s => s === null ? null : s.includes('.') ? s : Number(s)

watchForUpdates({
  // A session can beep only after a click on the page, so it is not interrupted.
  ready: () => !side.used && !$('dialog').open && $('menu').hidden && !suggest.open && !composing && !press && !pane.now().session
    && !notices.has('away') && document.activeElement !== $('search') && !document.activeElement?.closest?.('.pane'),
  async place() {
    syncCursor()
    await leave()
    if (!store.safe) return null
    const c = shown.cursor
    return {
      zoom: core.zoomIndex(state), hideDone: shown.hideDone, query: shown.query, scroll: scrollY, calendar: calendar.open,
      cursor: c && { id: inOrder(c.id ?? c.head), field: c.field ?? 'text', pos: c.pos ?? 0 }, focus: !!document.activeElement?.closest('#outline, #title'),
    }
  },
})

function goBack(place) {
  if (place.hideDone !== shown.hideDone) state = core.step(state, cmd.toggleHideDone())
  state = core.step(state, cmd.zoomTo(place.zoom))
  if (place.query) state = core.step(state, cmd.search(place.query))
  if (place.cursor) state = core.step(state, cmd.setCursor({ ...place.cursor, id: asKey(place.cursor.id) }))
  draw()
  if (place.calendar && !narrow()) $('days').click()
  if (place.focus) placeCursor()
  scrollTo(0, place.scroll)
}

// ----- Start -----

/** Puts the cursor in an outline that has nothing in it yet. */
function startWriting() {
  if (!reading && !matchMedia('(pointer: coarse)').matches && core.count(state) === 1 && shown.rows.length) {
    run(cmd.setCursor({ id: shown.rows[0].id, field: 'text', pos: 1e9 }))
  }
}

draw()
const before = placeBefore()
if (before) goBack(before)
setInterval(beat, 1000)
if (!followHash()) history.replaceState(spot(core.zoomOf(state)), '')
if (store.damaged !== null) {
  notice('damaged', 'The saved outline could not be read, at least not all of it. The damaged data has been kept.',
    [['Download it', () => saveFile('bulletproof-damaged.txt', store.damaged)], ['Close', () => {}]])
}
offerBackup()
if (!before && !atSide) startWriting()
if (!atSide) side.back()

trying = true // no reminder before it was tried
showDriveState()
trying = false
reconnect()
// Another device may have gone on with the session.
await Promise.race([drive.started, new Promise(yes => setTimeout(yes, 5000))])
if (navigator.locks) {
  navigator.locks.request('bulletproof.clock', { ifAvailable: true }, lock => {
    if (lock) { own(); return new Promise(() => {}) }
    // What the other tab saved when it closed gets here first.
    navigator.locks.request('bulletproof.clock', () => { setTimeout(own, 500); return new Promise(() => {}) })
  })
} else own()

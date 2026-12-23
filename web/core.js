// The bridge between the browser and the application, which is generated from
// Dafny. It only converts values: strings, numbers and options.
import { _dafny, BigNumber, Base, Edits, Opml, Text, App } from './generated.js'

// Dafny's runtime joins sequences by passing every element as an argument,
// which overflows the stack for long texts. This does the same with a loop.
_dafny.Seq.Concat = (a, b) => {
  const n = a.length, m = b.length
  const r = new _dafny.Seq()
  r.length = n + m
  for (let i = 0; i < n; i++) r[i] = a[i]
  for (let i = 0; i < m; i++) r[n + i] = b[i]
  return r
}

const chars = new Map()
const char = c => {
  let r = chars.get(c)
  if (!r) {
    r = new _dafny.CodePoint(c.codePointAt(0))
    if (chars.size < 5000) chars.set(c, r)
  }
  return r
}

/** A JavaScript string as a Dafny string. Lone surrogates become U+FFFD. */
export function toDafny(s) {
  const r = new _dafny.Seq()
  for (const c of s) r.push(char(c >= '\ud800' && c <= '\udfff' && c.length === 1 ? '\ufffd' : c))
  return r
}

const known = new WeakMap()
/** A Dafny string as a JavaScript string. */
export function fromDafny(s) {
  if (typeof s === 'string') return s
  let r = known.get(s)
  if (r === undefined) {
    const parts = []
    for (let i = 0; i < s.length; i += 4096) {
      parts.push(String.fromCodePoint(...Array.prototype.slice.call(s, i, i + 4096).map(c => c.value)))
    }
    r = parts.join('')
    known.set(s, r)
  }
  return r
}

const num = n => new BigNumber(n)
const some = v => v === null ? Base.Option.create_None() : Base.Option.create_Some(num(v))
const option = o => o.is_None ? null : o.dtor_value

// Positions in a text: the browser counts UTF-16 units, Dafny counts code
// points.
export const toPoints = (s, units) => { let n = 0, i = 0; for (const c of s) { if (i >= units) break; i += c.length; n++ } return n }
export const toUnits = (s, points) => { let n = 0, i = 0; for (const c of s) { if (n >= points) break; i += c.length; n++ } return i }

const field = f => f === 'note' ? App.Field.create_NoteField() : App.Field.create_TextField()
const K = App.Command
const cursor = c =>
  !c ? App.Cursor.create_Nowhere()
    : 'anchor' in c ? App.Cursor.create_Range(num(c.anchor), num(c.head))
      : App.Cursor.create_Caret(num(c.id), field(c.field), num(c.pos))

/** Every command the application has. */
export const command = {
  setText: (id, text, pos, join) => K.create_SetText(num(id), toDafny(text), num(pos), join),
  setNote: (id, text, pos, join) => K.create_SetNote(num(id), toDafny(text), num(pos), join),
  enter: (id, a, b) => K.create_Enter(num(id), num(a), num(b)),
  backspace: id => K.create_Backspace(num(id)),
  deleteForward: id => K.create_DeleteForward(num(id)),
  indent: (x, y) => K.create_Indent(num(x), num(y)),
  outdent: (x, y) => K.create_Outdent(num(x), num(y)),
  moveUp: (x, y) => K.create_MoveUp(num(x), num(y)),
  moveDown: (x, y) => K.create_MoveDown(num(x), num(y)),
  moveTo: (x, y, target, place) => K.create_MoveTo(num(x), num(y), num(target), Edits.Place['create_' + place]()),
  delete: (x, y) => K.create_Delete(num(x), num(y)),
  duplicate: (x, y) => K.create_Duplicate(num(x), num(y)),
  toggleDone: (x, y) => K.create_ToggleDone(num(x), num(y)),
  setCollapsed: (id, v) => K.create_SetCollapsed(num(id), v),
  addLast: () => K.create_AddLast(),
  paste: (id, a, b, own, html, plain) =>
    K.create_Paste(num(id), num(a), num(b), toDafny(own), toDafny(html), toDafny(plain)),
  replace: items => K.create_Replace(items),
  zoomTo: id => K.create_ZoomTo(some(id)),
  zoomOut: () => K.create_ZoomOut(),
  search: q => K.create_Search(toDafny(q)),
  toggleHideDone: () => K.create_ToggleHideDone(),
  setCursor: c => K.create_SetCursor(cursor(c)),
  extend: down => K.create_Extend(down),
  undo: () => K.create_Undo(),
  redo: () => K.create_Redo(),
}

const api = App.__default
export const step = (state, cmd) => api.Step(state, cmd)
export const fresh = () => api.Fresh()
export const load = text => option(api.Load(toDafny(text)))
export const save = state => fromDafny(api.Save(state))

const item = x => ({
  id: x.dtor_id.toNumber(), text: x.dtor_text, note: x.dtor_note,
  done: x.dtor_done, collapsed: x.dtor_collapsed,
})

/** What to draw. */
export function view(state) {
  const title = option(api.Title(state))
  return {
    title: title && item(title),
    crumbs: Array.from(api.Crumbs(state), item),
    rows: Array.from(api.Rows(state), r => ({ ...item(r.dtor_item), level: r.dtor_level.toNumber(), parent: r.dtor_parent })),
    hideDone: state.dtor_hideDone,
    query: fromDafny(state.dtor_query),
    cursor: getCursor(state),
    canUndo: state.dtor_past.length > 0,
    canRedo: state.dtor_future.length > 0,
  }
}

export function getCursor(state) {
  const c = state.dtor_cursor
  if (c.is_Caret) return { id: c.dtor_id.toNumber(), field: c.dtor_field.is_NoteField ? 'note' : 'text', pos: c.dtor_pos.toNumber() }
  if (c.is_Range) return { anchor: c.dtor_anchor.toNumber(), head: c.dtor_head.toNumber() }
  return null
}

export const zoomOf = state => option(state.dtor_zoom)?.toNumber() ?? null
/** The position of the zoomed item. After saving and loading, it is its id. */
export const zoomIndex = state => option(api.RootRow(state))?.toNumber() ?? null
export const count = state => state.dtor_doc.dtor_items.length

/** The items in a backup, or the reason why it cannot be read. */
export function readBackup(text) {
  const r = Opml.__default.Read(toDafny(text))
  return r.is_Good ? { items: r.dtor_items } : { error: fromDafny(r.dtor_why) }
}

export function copy(state, x, y) {
  const c = option(api.Copy(state, num(x), num(y)))
  return c && { own: fromDafny(c.dtor_own), html: fromDafny(c.dtor_html), plain: fromDafny(c.dtor_plain) }
}

/** A text in pieces: plain text, tags and links. */
export const segments = text => Array.from(Text.__default.Segments(text), s => ({
  kind: s.dtor_kind.is_Tag ? 'tag' : s.dtor_kind.is_Link ? 'link' : 'plain', text: fromDafny(s.dtor_text),
}))

export const backupDue = (now, since, declined, every, changed) =>
  api.BackupDue(num(now), num(since), num(declined), num(every), changed)

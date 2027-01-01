// The bridge between the browser and the application, which is generated from
// Dafny. It only converts values: strings, numbers and options.
import { _dafny, BigNumber, Base, Edits, Opml, Text, App, Entries, Timer, Outline, Dates, Calendar, Format, Mirror, Links, Reminders, Highlight, Board, Kinds, Markdown, Size } from './generated.js'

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

// The same item can be on the page more than once: in its own place, and under
// each unfolded mirror of an item around it. The page names its rows with
// keys. A key is the identifier of the item, after those of the mirrors that
// the row is under, such as '7.12'. Without mirrors it is just a number.
const keyOf = (at, id) => at.length ? [...Array.from(at, n => n.toString()), id.toString()].join('.') : id.toNumber()
const placeOf = key => typeof key === 'number' ? [] : String(key).split('.').slice(0, -1)
const ident = key => num(typeof key === 'number' ? key : String(key).split('.').at(-1))
const place = list => _dafny.Seq.of(...list.map(num))
/** A command that applies to a row, at the place where the row is. */
const at = (key, c) => ({ key, c })
const option = o => o.is_None ? null : o.dtor_value

// Positions in a text: the browser counts UTF-16 units, Dafny counts code
// points.
export const toPoints = (s, units) => { let n = 0, i = 0; for (const c of s) { if (i >= units) break; i += c.length; n++ } return n }
export const toUnits = (s, points) => { let n = 0, i = 0; for (const c of s) { if (n >= points) break; i += c.length; n++ } return i }

const field = f => f === 'note' ? App.Field.create_NoteField() : App.Field.create_TextField()
const K = App.Command
function setCursor(c) {
  if (!c) return K.create_SetCursor(App.Cursor.create_Nowhere(), place([]))
  if ('id' in c) return K.create_SetCursor(App.Cursor.create_Caret(ident(c.id), field(c.field), num(c.pos)), place(placeOf(c.id)))
  // Items that are selected together are in one place, so what is selected
  // under a mirror counts as the mirror if the other end is outside of it.
  const x = String(c.anchor).split('.'), y = String(c.head).split('.')
  let n = 0
  while (n < x.length - 1 && n < y.length - 1 && x[n] === y[n]) n++
  return K.create_SetCursor(App.Cursor.create_Range(num(x[n]), num(y[n])), place(x.slice(0, n)))
}

/** Every command the application has. */
export const command = {
  /** `kinds` are styles that were turned on or off just before typing. */
  setText: (id, text, pos, join, kinds = []) => at(id, K.create_SetText(ident(id), toDafny(text), num(pos), join, _dafny.Seq.of(...kinds.map(toDafny)))),
  style: (id, a, b, kind) => at(id, K.create_Style(ident(id), num(a), num(b), toDafny(kind))),
  styleRun: (x, y, kind) => at(x, K.create_StyleRun(ident(x), ident(y), toDafny(kind))),
  setNote: (id, text, pos, join) => at(id, K.create_SetNote(ident(id), toDafny(text), num(pos), join)),
  enter: (id, a, b) => at(id, K.create_Enter(ident(id), num(a), num(b))),
  backspace: id => at(id, K.create_Backspace(ident(id))),
  deleteForward: id => at(id, K.create_DeleteForward(ident(id))),
  indent: (x, y) => at(x, K.create_Indent(ident(x), ident(y))),
  outdent: (x, y) => at(x, K.create_Outdent(ident(x), ident(y))),
  moveUp: (x, y) => at(x, K.create_MoveUp(ident(x), ident(y))),
  moveDown: (x, y) => at(x, K.create_MoveDown(ident(x), ident(y))),
  moveTo: (x, y, target, place) => at(x, K.create_MoveTo(ident(x), ident(y), ident(target), Edits.Place['create_' + place]())),
  delete: (x, y) => at(x, K.create_Delete(ident(x), ident(y))),
  duplicate: (x, y) => at(x, K.create_Duplicate(ident(x), ident(y))),
  toggleDone: (x, y) => at(x, K.create_ToggleDone(ident(x), ident(y))),
  setCollapsed: (id, v) => K.create_SetCollapsed(ident(id), v),
  /** What items are: h1, h2, h3, todo, number, quote, code, divider, or '' for ordinary ones. */
  setKind: (x, y, kind) => at(x, K.create_SetKind(ident(x), ident(y), toDafny(kind))),
  addLast: () => K.create_AddLast(),
  /** A new item after the last one under an item. */
  addIn: id => at(id, K.create_AddIn(ident(id))),
  setBoard: (id, on) => K.create_SetBoard(ident(id), on),
  paste: (id, a, b, own, html, plain) =>
    at(id, K.create_Paste(ident(id), num(a), num(b), toDafny(own), toDafny(html), toDafny(plain))),
  /** As it is: lines become one code block. */
  pasteRaw: (id, a, b, plain) => at(id, K.create_PasteRaw(ident(id), num(a), num(b), toDafny(plain))),
  /** These two need `timing.giveRefs` first. */
  putMirror: (of, id) => at(id, K.create_PutMirror(ident(of), ident(id))),
  mirrorTo: (x, y, target, place) => at(x, K.create_MirrorTo(ident(x), ident(y), ident(target), Edits.Place['create_' + place]())),
  replace: items => K.create_Replace(items),
  zoomTo: id => K.create_ZoomTo(id === null ? Base.Option.create_None() : Base.Option.create_Some(ident(id))),
  zoomOut: () => K.create_ZoomOut(),
  search: q => K.create_Search(toDafny(q)),
  toggleHideDone: () => K.create_ToggleHideDone(),
  setCursor,
  extend: down => K.create_Extend(down),
  undo: () => K.create_Undo(),
  redo: () => K.create_Redo(),
}

const T = Timer.Command
/** Commands for time tracking. Wall times are in seconds. */
export const timing = {
  toggleTimed: id => T.create_ToggleTimed(ident(id)),
  toggleSingle: id => T.create_ToggleSingle(ident(id)),
  /** Whether an item in a timed list has no time, with what is under it. */
  toggleUntimed: id => T.create_ToggleUntimed(ident(id)),
  toggleStar: id => T.create_ToggleStar(ident(id)),
  toggleSearch: q => T.create_ToggleSearch(toDafny(q)),
  /** The length of sessions. */
  setLength: minutes => T.create_SetLength(num(minutes)),
  /** The time spent on an item in all, and the minutes that it is meant to take (0 for the usual ones). */
  setTime: (id, ms) => T.create_SetTime(ident(id), num(ms)),
  setAllotted: (id, minutes) => T.create_SetAllotted(ident(id), num(minutes)),
  resetTimes: id => T.create_ResetTimes(ident(id)),
  remove: id => T.create_DropItem(ident(id)),
  giveRefs: (x, y) => at(x, T.create_GiveRefs(ident(x), ident(y))),
  openDay: day => T.create_OpenDay(num(day)),
  track: (id, wall) => T.create_Track(ident(id), num(wall)),
  pause: wall => T.create_Pause(num(wall)),
  /** Lets the running entry begin at another minute. */
  startAt: (from, wall) => T.create_StartAt(num(from), num(wall)),
  /** A session begins and ends. */
  begin: wall => T.create_Begin(num(wall)),
  finish: wall => T.create_Finish(num(wall)),
  /** Time goes to a task of a list, or to the next one, until `rest`. */
  work: (list, task = null) => T.create_Work(ident(list), task === null ? Base.Option.create_None() : Base.Option.create_Some(ident(task))),
  rest: () => T.create_Rest(),
  /** More minutes for a task that is overtime. */
  more: minutes => T.create_More(num(minutes)),
  interrupt: () => T.create_Break(),
  uninterrupt: () => T.create_Unbreak(),
  /** Time passes. A session and the time on a task end if the page was not open for longer than `gap`. */
  tock: (gap, wall) => T.create_Tock(num(gap), num(wall)),
  /** Notes in the outline that the page is open now. */
  here: () => T.create_Here(),
}

const api = App.__default
const clock = Timer.__default

/** Runs a command of the outliner, or one for time tracking. `now` is in milliseconds. */
export function step(state, cmd, now = Date.now()) {
  if ('key' in cmd) {
    const { key, c } = cmd
    const here = Array.from(state.dtor_at, n => n.toString()).join('.')
    // The cursor goes where the command applies.
    if (placeOf(key).join('.') !== here) state = step(state, setCursor({ id: key, field: 'text', pos: 0 }), now)
    cmd = c
  }
  return clock.Step(state, cmd instanceof K ? T.create_Edit(cmd) : cmd, num(now))
}
export const fresh = () => clock.Start(api.Fresh())
export const load = text => { const a = option(api.Load(toDafny(text))); return a && clock.Start(a) }
/** The state for the items of the log. */
export const fromItems = items => clock.Start(api.FromItems(items))
export const save = state => fromDafny(api.Save(state))
/** When the page was last open while a timer was running, or null. */
export const lastSeen = state => option(clock.LastSeen(state.dtor_doc.dtor_items))?.toNumber() ?? null
/** Takes over the time that older versions kept outside of the outline. */
export const takeOver = (state, last, pending) => clock.TakeOver(state, num(last), num(pending))

const MARK = Entries.__default.MarkKey()
/** Which of the app's own items this is: calendar, tracking, entries or sessions. Others have ''. */
const systemOf = x => {
  if (!x.dtor_meta.length) return ''
  const mark = option(Outline.__default.Get(x.dtor_meta, MARK))
  return mark ? fromDafny(mark) : ''
}

const item = x => ({
  id: x.dtor_id.toNumber(), text: x.dtor_text, note: x.dtor_note,
  done: x.dtor_done, collapsed: x.dtor_collapsed, system: systemOf(x), kind: fromDafny(Kinds.__default.KindOf(x)), board: Board.__default.IsBoard(x), raw: x,
})

/** What to draw. */
export function view(state) {
  const title = option(api.Title(state))
  return {
    title: title && item(title),
    crumbs: Array.from(api.Crumbs(state), item),
    rows: Array.from(api.Rows(state), r => ({
      ...item(r.dtor_item), id: keyOf(r.dtor_at, r.dtor_item.dtor_id), level: r.dtor_level.toNumber(), parent: r.dtor_parent, mirror: r.dtor_mirror, kind: fromDafny(r.dtor_kind), number: r.dtor_number.toNumber(),
    })),
    board: api.OnBoard(state),
    hideDone: state.dtor_hideDone,
    query: fromDafny(state.dtor_query),
    cursor: getCursor(state),
    timed: clock.PageList(state).is_Some,
  }
}

/** The item that a mirror stands for, or the item itself. */
export const original = (state, id) => Mirror.__default.OwnId(state.dtor_doc.dtor_items, ident(id)).toNumber()

/** On a board, the heading of the column next to the one that an item is in, or null. */
export function columnBeside(v, id, right) {
  const i = v.rows.findIndex(x => x.id === id)
  if (i < 0) return null
  const c = option(Board.__default.Beside(_dafny.Seq.of(...v.rows.map(x => num(x.level))), num(i), right))
  return c && v.rows[c.toNumber()].id
}

/** Whether the page itself has something to undo or redo. */
export const canUndo = state => state.dtor_past.length > 0
export const canRedo = state => state.dtor_future.length > 0

export function getCursor(state) {
  const c = state.dtor_cursor, at = state.dtor_at
  if (c.is_Caret) return { id: keyOf(at, c.dtor_id), field: c.dtor_field.is_NoteField ? 'note' : 'text', pos: c.dtor_pos.toNumber() }
  if (c.is_Range) return { anchor: keyOf(at, c.dtor_anchor), head: keyOf(at, c.dtor_head) }
  return null
}

export const zoomOf = state => option(state.dtor_zoom)?.toNumber() ?? null
/** The position of the zoomed item. After saving and loading, it is its id. */
export const zoomIndex = state => option(api.PageRoot(state))?.toNumber() ?? null
export const indexOf = (state, id) => state.dtor_doc.dtor_items.findIndex(x => x.dtor_id.eq(ident(id)))
export const count = state => state.dtor_doc.dtor_items.length
/** Whether nothing is written in it. */
export const isBlank = state => count(state) === 0 || (count(state) === 1 && (([x]) => !x.dtor_text.length && !x.dtor_note.length)(state.dtor_doc.dtor_items))

/** The items in a backup, or the reason why it cannot be read. */
export function readBackup(text) {
  const r = Opml.__default.Read(toDafny(text))
  return r.is_Good ? { items: r.dtor_items } : { error: fromDafny(r.dtor_why) }
}

const clip = c => c && { own: fromDafny(c.dtor_own), html: fromDafny(c.dtor_html), plain: fromDafny(c.dtor_plain) }
export const copy = (state, x, y, cut = false) => clip(option(api.Copy(state, ident(x), ident(y), cut)))
/** Mirrors of the items, for the clipboard. The items need references. */
export const copyMirrors = (state, x, y) => clip(option(api.CopyMirrors(state, ident(x), ident(y))))

/** Items, or the whole page, as a Markdown document. */
export const copyMarkdown = (state, x, y) => { const t = option(api.CopyMarkdown(state, ident(x), ident(y))); return t && fromDafny(t) }
export const pageMarkdown = state => fromDafny(api.PageMarkdown(state))
/** A clipping as if it had been copied and not cut. */
export function asCopy(own) {
  let s = option(api.Load(toDafny(own)))
  if (!s) return ''
  const items = s.dtor_doc.dtor_items
  if (!items.length) return ''
  s = clock.Start(s)
  const top = Array.from(items).filter(x => x.dtor_depth.isZero())
  return copy(s, top[0].dtor_id.toNumber(), top.at(-1).dtor_id.toNumber())?.own ?? ''
}

/** The text of an item in pieces, each with its look: plain, a tag or a link, and its styles. */
export const pieces = raw => Array.from(Format.__default.Pieces(raw), p => {
  const kinds = Array.from(p.dtor_kinds, fromDafny), text = fromDafny(p.dtor_text)
  const href = kinds.find(k => k.startsWith('a:'))?.slice(2) ?? (p.dtor_kind.is_Link ? text : null)
  return { text, kinds, tag: p.dtor_kind.is_Tag, href }
})

/** A part of one text for the clipboard. */
export function copyText(state, id, a, b) {
  const c = api.CopyText(state, ident(id), num(a), num(b))
  return { html: fromDafny(c.dtor_html), plain: fromDafny(c.dtor_plain) }
}

/** Where the tag that ends at `pos` begins, or null. Positions are in code points. */
export const tagStart = (text, pos) => option(Text.__default.TagStart(toDafny(text), num(pos)))?.toNumber() ?? null

const isMirror = x => Mirror.__default.IsMirror(x)

const tagsOf = new WeakMap()
let tagsIn = null, allTags = []
/** All tags, the most used first. */
export function tags(state) {
  const items = state.dtor_doc.dtor_items
  if (items === tagsIn) return allTags
  const seen = new Map()
  for (const x of items) {
    if (isMirror(x)) continue
    let list = tagsOf.get(x)
    if (!list) {
      list = [x.dtor_text, x.dtor_note].filter(t => t.length && /[#@]/.test(fromDafny(t)))
        .flatMap(t => Array.from(Text.__default.TagsIn(t, num(0)), fromDafny))
      tagsOf.set(x, list)
    }
    for (const t of list) {
      const key = t.toLowerCase(), had = seen.get(key)
      if (had) had.count++
      else seen.set(key, { name: t, key, count: 1 })
    }
  }
  tagsIn = items
  allTags = [...seen.values()].sort((a, b) => b.count - a.count || (a.key < b.key ? -1 : 1))
  return allTags
}

export const backupDue = (now, since, declined, every, changed) =>
  api.BackupDue(num(now), num(since), num(declined), num(every), changed)

export const lockDue = ({ now, used, left, after, leaving, timing }) =>
  api.LockDue(num(now), num(used), left === null ? Base.Option.create_None() : Base.Option.create_Some(num(left)), num(after), leaving, timing)
/** Whether an outline can stay open for longer with the rule `b` than with `a`. */
export const looser = (a, b) => api.Looser(num(a.after), a.leaving, num(b.after), b.leaving)
/** One of the sizes that the text can have, in percent, and the one next to it. */
export const textSize = kept => Size.__default.TextSize(num(Math.round(kept))).toNumber()
export const otherTextSize = (now, larger) => Size.__default.OtherTextSize(num(now), larger).toNumber()

// ----- Time tracking -----

const itemOrNull = o => { const x = option(o); return x && { id: x.dtor_id.toNumber(), name: fromDafny(x.dtor_text) } }
const taskRow = r => ({
  id: r.dtor_id.toNumber(), active: r.dtor_active, pinned: r.dtor_pinned, step: r.dtor_step, single: r.dtor_single,
  open: r.dtor_open, ms: r.dtor_ms.toNumber(), breaks: r.dtor_breaks.toNumber(), estimate: r.dtor_estimate.toNumber(),
  session: fromDafny(r.dtor_session), leaf: r.dtor_leaf, allotted: r.dtor_allotted.toNumber(), under: r.dtor_under.toNumber(),
  untimed: r.dtor_untimed, overrun: r.dtor_overrun,
})
const session = x => ({
  id: x.dtor_id.toNumber(), name: fromDafny(x.dtor_name), start: x.dtor_start.toNumber(),
  end: option(x.dtor_end)?.toNumber() ?? null, spent: x.dtor_spent.toNumber(), planned: x.dtor_planned.toNumber(),
  breaks: x.dtor_breaks.toNumber(), tasks: x.dtor_tasks.toNumber(),
})

/** The tasks of the timed list on the page, for the rows on screen. */
export const taskRows = (state, now = Date.now()) => Array.from(clock.TaskRows(state, num(now)), taskRow)
/** Those that change every second. */
export const liveRows = (state, now = Date.now()) => Array.from(clock.LiveRows(state, num(now)), taskRow)

export function panel(state, wall, now = Date.now()) {
  const p = clock.PanelOf(state, num(wall), num(now))
  const span = option(p.dtor_tracking), s = option(p.dtor_session)
  return {
    project: itemOrNull(p.dtor_project), list: itemOrNull(p.dtor_list),
    tracking: span && { name: fromDafny(span.dtor_name), start: span.dtor_start.toNumber(), seconds: span.dtor_end.minus(span.dtor_start).toNumber() },
    here: p.dtor_here, session: s && session(s), timing: itemOrNull(p.dtor_timing),
    task: itemOrNull(p.dtor_task), taskMs: p.dtor_taskMs.toNumber(), over: option(p.dtor_over)?.toNumber() ?? null, canStart: p.dtor_canStart,
    length: p.dtor_length.toNumber(), leaves: p.dtor_leaves.toNumber(), minutes: p.dtor_minutes.toNumber(), allotted: p.dtor_allotted.toNumber(), allDone: p.dtor_allDone,
  }
}
/** What it would mean to let the running entry begin at another minute. */
export function planStart(state, from, wall) {
  const p = clock.PlanStart(state.dtor_doc.dtor_items, num(from), num(wall)), c = option(p.dtor_clash)
  return {
    start: p.dtor_start.toNumber(), future: p.dtor_future,
    clash: c && { name: fromDafny(c.dtor_name), start: c.dtor_start.toNumber(), end: c.dtor_end.toNumber() },
  }
}
export const sessions = (state, now = Date.now()) => Array.from(clock.Sessions(state, num(now)), session)
export const report = (state, period, wall) =>
  Array.from(clock.ReportFor(state, Entries.Period['create_' + period](), num(wall)), r => ({ name: fromDafny(r.dtor_name), seconds: r.dtor_seconds.toNumber() }))
    .sort((a, b) => b.seconds - a.seconds)
/** How much of the tracked time had a task, for each of the periods, in seconds. */
export const focus = (state, periods, wall, now = Date.now()) =>
  Array.from(clock.FocusFor(state, _dafny.Seq.of(...periods.map(p => Entries.Period['create_' + p]())), num(wall), num(now)), f => ({ tasks: f.dtor_tasks.toNumber(), all: f.dtor_all.toNumber() }))
export const marked = (state, what) => option(clock.MarkedItem(state, Entries.__default[what]()))?.toNumber() ?? null
const hasKey = (state, id, key) => {
  const s = state.dtor_doc.dtor_items
  const own = Mirror.__default.OwnId(s, ident(id))
  const x = s.find(i => i.dtor_id.eq(own))
  return !!x && Outline.__default.Get(x.dtor_meta, toDafny(key)).is_Some
}
export const isTimed = (state, id) => hasKey(state, id, 'timed')
export const isBoard = (state, id) => {
  const own = original(state, id), x = state.dtor_doc.dtor_items.find(i => i.dtor_id.eq(own))
  return !!x && Board.__default.IsBoard(x)
}
export const isStarred = (state, id) => hasKey(state, id, 'own-star')
export const isOverrun = (state, id) => hasKey(state, id, 'own-overrun')
/** The starred items and searches. */
export const stars = state => {
  const items = state.dtor_doc.dtor_items
  return { items: Array.from(clock.Starred(items, num(0)), x => itemOf(state, x.dtor_id.toNumber())), searches: Array.from(clock.Searches(items), x => fromDafny(x.dtor_text)) }
}
/** Whether the item itself is marked as one without time. */
export const isUntimed = (state, id) => hasKey(state, id, 'untimed')

export const taskHue = (ms, minutes = 10) => clock.TaskHue(num(ms), num(minutes)).toNumber()
export const sessionHue = (left, planned) => clock.SessionHue(num(left), num(planned)).toNumber()
export const beeps = (planned, spent) => clock.Beeps(num(planned), num(spent)).toNumber()
export const face = (ms, whole = false) => fromDafny(clock.Face(num(Math.trunc(ms)), whole))
export const units = ms => fromDafny(clock.Units(num(ms)))
export const dayText = wall => fromDafny(Dates.__default.DayText(num(wall)))
export const clockText = wall => fromDafny(Dates.__default.ClockText(num(wall)))

// ----- Calendar -----

const calendar = Calendar.__default
let foundIn = null, foundDays = null

/** The items on each day, by the number of the day since 1970. */
export function found(state) {
  const items = state.dtor_doc.dtor_items
  if (items !== foundIn) {
    foundIn = items
    foundDays = new Map()
    for (const f of calendar.Find(items)) {
      const day = f.dtor_day.toNumber()
      if (!foundDays.has(day)) foundDays.set(day, [])
      foundDays.get(day).push(f.dtor_id.toNumber())
    }
  }
  return foundDays
}
/** The days whose page has something on it. */
export const dayPages = state => new Set(Array.from(calendar.Pages(state.dtor_doc.dtor_items, num(0)), f => f.dtor_day.toNumber()))
/** The day whose page is open, or null. */
export const openDay = state => {
  const r = option(api.PageRoot(state))
  return r === null ? null : option(calendar.DayOfPage(state.dtor_doc.dtor_items[r.toNumber()]))?.toNumber() ?? null
}
/** The month that a day is in. */
export function monthWith(day) {
  const m = calendar.MonthWith(num(day))
  return { year: m.dtor_year.toNumber(), month: m.dtor_month.toNumber(), first: m.dtor_first.toNumber(), count: m.dtor_count.toNumber(), weekday: m.dtor_weekday.toNumber() }
}
export const itemOf = (state, id) => {
  const i = indexOf(state, id)
  return i < 0 ? null : { ...item(state.dtor_doc.dtor_items[i]), path: Array.from(calendar.Path(state, num(id)), item) }
}

// ----- Code blocks -----

/** The parts of a code: comments, texts, numbers and words of the language. */
export const tokens = (code, lang) => Array.from(Highlight.__default.Tokens(toDafny(code), toDafny(lang)), t => ({
  kind: t.dtor_kind.is_Usual ? '' : t.dtor_kind.is_Comment ? 'comment' : t.dtor_kind.is_Quoted ? 'quoted' : t.dtor_kind.is_Number ? 'number' : 'word', text: fromDafny(t.dtor_text),
}))

/** The parts of a Markdown text: headings, paragraphs, entries of lists and so on. `at` is where each begins, in code points. */
export const markdown = text => Array.from(Markdown.__default.Read(toDafny(text)), p => {
  const x = p.dtor_item, kind = fromDafny(p.dtor_kind)
  return {
    kind, n: p.dtor_n.toNumber(), at: p.dtor_at.toNumber(), depth: x.dtor_depth.toNumber(), box: p.dtor_box, done: x.dtor_done, item: x, note: fromDafny(x.dtor_note), lang: fromDafny(x.dtor_text),
    // The first line of a table has its headings, and the second one only dashes.
    table: kind === 'table' ? fromDafny(x.dtor_note).split('\n').filter((_, i) => i !== 1).map(l => Array.from(Markdown.__default.Cells(toDafny(l)))) : null,
  }
})

// ----- Reminders -----

const R = Reminders.__default
let remindIn = null, remindList = null
const reminders = state => {
  const items = state.dtor_doc.dtor_items
  if (items !== remindIn) { remindIn = items; remindList = R.All(items) }
  return remindList
}
/** The reminders after one moment and until another, by the clock on the wall. */
export const due = (state, after, until) => Array.from(R.Due(reminders(state), num(after), num(until)), m => ({ id: m.dtor_id.toNumber(), at: m.dtor_at.toNumber() }))
export const NEVER = 1e12

// ----- Links between items -----

const L = Links.__default
/** What links to an item call it, or '' before `timing.giveRefs`. */
export const refOf = (state, id) => {
  const s = state.dtor_doc.dtor_items, own = Mirror.__default.OwnId(s, ident(id)), x = s.find(i => i.dtor_id.eq(own))
  const ref = x && option(Outline.__default.Get(x.dtor_meta, toDafny('own-ref')))
  return ref ? fromDafny(ref) : ''
}
/** What an address calls an item, or null if it is not one of an item. */
export const refIn = address => { const r = option(L.RefIn(toDafny(address))); return r && fromDafny(r) }
/** The item of a link, or null. */
export const byRef = (state, ref) => option(L.Find(state.dtor_doc.dtor_items, toDafny(ref), num(0)))?.toNumber() ?? null
export const linkTo = (app, ref) => app + fromDafny(L.Sign()) + ref
/** The items that link to one. */
export const backlinks = (state, ref) => Array.from(L.Backlinks(state.dtor_doc.dtor_items, toDafny(ref)), n => itemOf(state, n.toNumber()))

/** Items whose text has all the words, to choose one from. Those that begin
    with the words come first. Leaves out the items of `except`, and mirrors. */
export function choices(state, words, except, max) {
  const items = state.dtor_doc.dtor_items, want = words.toLowerCase().split(/\s+/).filter(Boolean), whole = want.join(' ')
  const not = new Set(except.map(id => Mirror.__default.OwnId(items, ident(id)).toNumber())), first = [], rest = []
  for (const x of items) {
    if (first.length === max) break
    const text = fromDafny(x.dtor_text), id = x.dtor_id.toNumber()
    if (!text.trim() || isMirror(x) || not.has(id)) continue
    const low = text.trim().toLowerCase()
    if (low.startsWith(whole)) first.push(id)
    else if (rest.length < max && want.every(w => low.includes(w))) rest.push(id)
  }
  return [...first, ...rest].slice(0, max).map(id => itemOf(state, id))
}
/** An item and all that is nested under it. */
export function under(state, id) {
  const items = state.dtor_doc.dtor_items, i = indexOf(state, id), r = []
  if (i < 0) return r
  for (let k = i; k < items.length && (k === i || items[k].dtor_depth.gt(items[i].dtor_depth)); k++) r.push(items[k].dtor_id.toNumber())
  return r
}
/** The last item at the top level, apart from some. */
export const lastRoot = (state, except) => {
  const x = Array.from(state.dtor_doc.dtor_items).findLast(x => x.dtor_depth.isZero() && !except.includes(x.dtor_id.toNumber()))
  return x ? x.dtor_id.toNumber() : null
}

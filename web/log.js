// The bridge to the log of changes, which is generated from Dafny. It only
// converts values: between versions of bullets there and plain objects, which
// can be stored in the browser and written as JSON.
import { _dafny, BigNumber, Base, Outline, Versions, History, Sync, Undo } from './generated.js'
import { toDafny, fromDafny } from './core.js'

const L = History.__default
const none = Base.Option.create_None(), some = Base.Option.create_Some
const list = a => _dafny.Seq.from(a)
const zero = new BigNumber(0), empty = toDafny('')
const small = Array.from({ length: 100 }, (_, i) => new BigNumber(i))
const num = n => small[n] ?? new BigNumber(n)

const uid = ([tab, k]) => Versions.Uid.create_Uid(tab, k)
const pair = u => [u.dtor_tab, u.dtor_k]
const nothing = Outline.Item.create_Item(zero, zero, empty, empty, false, false, list([]))

/** A version as a plain object. What is not there is empty, false or zero. */
function toPlain(v) {
  const x = v.dtor_item, r = { id: pair(v.dtor_id), n: v.dtor_n.toNumber(), tab: v.dtor_tab }
  if (!v.dtor_live) return { ...r, gone: true }
  if (v.dtor_parent.is_Some) r.under = pair(v.dtor_parent.dtor_value)
  r.pos = v.dtor_pos
  r.text = fromDafny(x.dtor_text)
  if (x.dtor_note.length) r.note = fromDafny(x.dtor_note)
  if (x.dtor_done) r.done = true
  if (x.dtor_collapsed) r.collapsed = true
  if (x.dtor_meta.length) r.meta = Array.from(x.dtor_meta, p => [fromDafny(p.dtor_key), fromDafny(p.dtor_value)])
  return r
}

const whole = n => { if (!Number.isSafeInteger(n)) throw new Error('Not a whole number'); return n }
const name = u => { if (!Array.isArray(u) || u.length !== 2) throw new Error('Not a name'); return uid(u.map(whole)) }
const text = s => { if (typeof s !== 'string') throw new Error('Not a text'); return s ? toDafny(s) : empty }

function fromPlain(v) {
  if (whole(v.n) < 0) throw new Error('Not a version')
  const item = v.gone ? nothing : Outline.Item.create_Item(zero, zero, text(v.text), text(v.note ?? ''), v.done === true, v.collapsed === true,
    list((v.meta ?? []).map(([k, w]) => Outline.Pair.create_Pair(text(k), text(w)))))
  return Versions.Ver.create_Ver(name(v.id), num(v.n), whole(v.tab), !v.gone, v.under ? some(name(v.under)) : none, whole(v.pos ?? 0), item)
}

/** Versions that come from storage, or null if they are damaged. */
export function read(plain) {
  try {
    const c = list(plain.map(fromPlain))
    return L.Sound(c) ? c : null
  } catch (e) { console.error(e); return null }
}
export const write = change => Array.from(change, toPlain)

export const start = tab => L.New(tab)
export const everything = log => log.dtor_table
/** Joins changes, which is faster than receiving them one by one. */
export const join = changes => Versions.__default.Join(list(changes))
export const receive = (log, change) => L.Receive(log, change)
/** The log with this outline, and the change that has to be stored. */
export const save = (log, items) => { const [next, change] = L.Save(log, items); return { log: next, change } }
/** The log with the changes of others and then this tab's own. */
export const yieldTo = (log, others, mine) => { const [next, change] = L.Yield(log, others, mine); return { log: next, change } }
export const open = log => { const [next, items] = L.Open(log); return { log: next, items } }
/** The newest version of a bullet as a plain object, or null. */
export function find(log, id) {
  const t = log.dtor_table, i = Versions.__default.FindVer(t, uid(id))
  return i < t.length ? toPlain(t[i]) : null
}
/** The number in `to` of the item that has the number `id` in `from`, or null. */
export const again = (from, to, id) => { const r = L.Again(from, to, num(id)); return r.is_Some ? r.dtor_value.toNumber() : null }
/** The number of the item with a lasting name, or null. */
export function numberOf(log, id) {
  const a = log.dtor_names.find(a => a.dtor_uid.dtor_tab === id[0] && a.dtor_uid.dtor_k === id[1])
  return a ? a.dtor_id.toNumber() : null
}

export const checkpointDue = (changes, versions, size) => L.CheckpointDue(num(changes), num(versions), num(size))
export const follows = (head, first) => L.Follows(num(head), num(first))
export const purgeUpTo = (older, newer) => L.PurgeUpTo(num(older), num(newer)).toNumber()

// ----- Undo -----

const U = Undo.__default
/** What a change did to a log that does not have it yet. */
export const stepOf = (log, change) => U.StepOf(log.dtor_table, change)
/** Two steps that count as one. */
export const both = (a, b) => U.Both(a, b)
/** The change that takes a step back, or that does it again. */
export const takeBack = (log, step, again) => U.TakeBack(log.dtor_table, again ? list(Array.from(step, U.Turned)) : step, log.dtor_tab)
export const writeStep = step => Array.from(step, e => [toPlain(e.dtor_was), toPlain(e.dtor_now)])
/** A step that comes from storage, or null if it is damaged. */
export function readStep(plain) {
  try {
    const was = read(plain.map(e => e[0])), now = read(plain.map(e => e[1]))
    if (!was || !now || plain.some(([a, b]) => `${a.id}` !== `${b.id}`)) return null
    return list(Array.from(was, (w, i) => Undo.Edit.create_Edit(w, now[i])))
  } catch (e) { console.error(e); return null }
}

// ----- Files on Google Drive -----

const S = Sync.__default
const toFiles = files => list(files.map(f => Sync.File.create_File(num(f.n), f.whole, num(Math.max(0, Math.round(f.age))))))
// There can be two files with the same number, if two devices were at it.
const named = (files, r) => {
  const keys = new Set(Array.from(r, f => `${f.dtor_whole}${f.dtor_n}`))
  return files.filter(f => keys.has(`${f.whole}${f.n}`))
}
/** The files that a device needs that has everything up to `have`. */
export function toRead(files, have) {
  const [r, top, enough] = S.ToRead(toFiles(files), num(have))
  return { files: named(files, r), top: top.toNumber(), enough }
}
/** Whether the files have less than everything up to `have`. */
export const older = (files, have) => S.Older(toFiles(files), num(have))
/** Files that are not needed any more, at most `max`. */
export const toRemove = (files, minAge, max) => named(files, S.ToRemove(toFiles(files), num(minAge), num(max)))
/** Files with a number that another file has too. */
export const twice = files => {
  const r = new Set(Array.from(S.Twice(toFiles(files)), n => n.toNumber()))
  return files.filter(f => !f.whole && r.has(f.n))
}

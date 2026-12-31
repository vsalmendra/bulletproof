// Browser storage: the outline, what was on screen, and when it was last
// backed up. The outline is in a log of changes, see journal.js. Each outline has
// all of this for itself.
import { mineOnly } from './side.js'
import * as core from './core.js'
import { makeJournal } from './journal.js'
import { command as cmd } from './core.js'
import { outlines, baseOf } from './outlines.js'
import { keys, makeVault, toBase64 } from './vault.js'

const BASE = baseOf(outlines.mine)
const OUTLINE = `${BASE}.outline` // from older versions, which had all of it in one text
const MOVED = `${BASE}.moved` // which text that was when the log took it over
const VIEW = mineOnly(`${BASE}.view`)
const BACKUP = `${BASE}.backup`
const TIMER = `${BASE}.timer` // from older versions
const DAMAGED = `${BASE}.damaged`
const DAY = 86400000

const readJson = key => {
  try { return JSON.parse(localStorage.getItem(key)) ?? {} } catch { return {} }
}

const sleep = ms => new Promise(yes => setTimeout(yes, ms))

/** Tells texts apart. */
function mark(text) {
  let h = 0x811c9dc5
  for (let i = 0; i < text.length; i++) h = Math.imul(h ^ text.charCodeAt(i), 0x01000193)
  return `${text.length}-${(h >>> 0).toString(16)}`
}

// Whether a change only notes when the page was last open.
const SEEN = 'own-seen'
const still = v => JSON.stringify({ ...v, n: 0, tab: 0, meta: (v.meta ?? []).filter(([k]) => k !== SEEN) })
function seen(versions, find) {
  let at = null
  for (const v of versions) {
    const had = find(v.id), time = v.meta?.find(([k]) => k === SEEN)
    if (!had || !time || still(had) !== still(v)) return false
    at = Number(time[1])
  }
  if (at) store.onSeen(at)
  return true
}

let edits = 0 // counts the changes on this page
let stored = 0 // how many of them are in the database
let timer = 0
let failed = false
let before = null // the outline when everything was stored
let clean = true
let fresh = false // whether the database is new

// What happened to the outline, for the undo history in the log. A `step` can be
// undone, `more` belongs to the step before it, and `rest` cannot be undone, such
// as counted time.
const itemsOf = state => state.dtor_doc.dtor_items
let last = null // the state up to which `happened` has everything
let happened = []
let opened = null // the outline as it was read
function add(kind, items) {
  const end = happened.at(-1)
  if (end && (kind === 'rest' ? end[0] === 'rest' : kind === 'more' && end[0] !== 'rest' && end[0] !== 'undo' && end[0] !== 'redo')) end[1] = items
  else happened.push([kind, items])
}
function compare() {
  const was = last, now = store.state()
  last = now
  if (!was || was === now) return
  const past = now.dtor_past, items = itemsOf(now)
  if (!now.dtor_made.eq(was.dtor_made)) {
    const before = itemsOf(past[past.length - 1])
    if (before !== itemsOf(was)) add('rest', before)
    add('step', items)
  } else if (past.length !== was.dtor_past.length) add(past.length < was.dtor_past.length ? 'undo' : 'redo', items)
  else if (items !== itemsOf(was)) add(past === was.dtor_past ? 'more' : 'rest', items)
}

const journal = makeJournal({
  changes() {
    compare()
    const list = happened
    happened = []
    return list
  },
  async quiet() { while (store.busy()) await sleep(200) },
  show(items, again) {
    store.onOther(core.fromItems(items), again)
    // Bringing mirrors in line may have changed something more.
    last = store.state()
    if (itemsOf(last) !== items) happened.push(['rest', itemsOf(last)])
  },
  seen,
  changed: () => store.onStored(),
  closed: () => store.onClosed(),
}, BASE)

function report(e) {
  if (e) console.error(e)
  if (failed === !!e) return
  failed = !!e
  store.onFail(failed)
}

export const store = {
  choices: [['Every day', DAY], ['Every week', 7 * DAY], ['Every month', 30 * DAY], ['Never', 0]],
  // `since` is the time of the last backup, or of the first change without one.
  backup: { every: 7 * DAY, last: 0, since: 0, declined: 0, changed: false, ...readJson(BACKUP) },
  damaged: null,
  /** The state of the page, and whether it is a bad moment to replace it. */
  state: () => null,
  busy: () => false,
  onFail: () => {},
  onOther: () => {},
  onSeen: () => {},
  /** There is something new in the database. */
  onStored: () => {},
  /** Another tab changed the encryption. */
  onClosed: () => {},
  /** What the log knows about Google Drive. */
  drive: journal.drive,
  onLate: () => {},

  /** Tells where the state of the page is. */
  begin(state) {
    this.state = state
    last = state()
    if (opened && itemsOf(last) !== opened) happened.push(['rest', itemsOf(last)])
    opened = null
  },

  /** The saved state, or a new one. If it is encrypted, `unlock(about)` gives
      the key. */
  async open(unlock) {
    let state
    try {
      const about = await journal.locks()
      if (about) {
        const key = await keys.find(about.id) ?? await unlock(about)
        keys.hold(about.id, key)
        journal.use(makeVault(about, key))
      }
      const { items, bad, created } = await journal.open(() => this.older().dtor_doc.dtor_items)
      state = core.fromItems(items)
      opened = items
      fresh = created
      outlines.begin(await journal.drive.state())
      if (bad.length) {
        // A page with a part of the outline is better than none.
        this.damaged = JSON.stringify(bad, (_, v) => v instanceof Uint8Array ? toBase64(v) : v)
        localStorage.setItem(DAMAGED, this.damaged)
        await journal.repair(bad)
      }
    } catch (e) {
      console.error(e)
      failed = true
      state ??= this.older()
    }
    try {
      const text = localStorage.getItem(OUTLINE)
      if (text !== null && localStorage.getItem(MOVED) === null) localStorage.setItem(MOVED, mark(text))
    } catch { /* it is only for a warning */ }
    const view = readJson(VIEW)
    if (view.hideDone) state = core.step(state, cmd.toggleHideDone())
    // Items are numbered by position when they are loaded.
    if (Number.isInteger(view.zoom) && view.zoom >= 0) state = core.step(state, cmd.zoomTo(view.zoom))
    return state
  },

  /** The outline that an older version of the page stored, or a new one. */
  older() {
    let text = null
    try { text = localStorage.getItem(OUTLINE) } catch { /* reported when saving */ }
    if (text === null) return core.fresh()
    let state = null
    try { state = core.load(text) } catch (e) { console.error(e) }
    if (!state) {
      this.damaged = text
      try { localStorage.setItem(DAMAGED, text) } catch { /* it stays in memory */ }
    }
    return state ?? core.fresh()
  },
  /** What a tab with an older version stored after the log took over, or null.
      `forget` is called when the user has seen it. */
  late() {
    let text = null
    try { text = localStorage.getItem(OUTLINE) } catch { /* there is none */ }
    if (text === null || [null, mark(text)].includes(localStorage.getItem(MOVED))) return null
    return { text, forget: () => localStorage.setItem(MOVED, mark(text)) }
  },

  /** The history of the log, for when the page has none. These give the number
      of an item that changed, or null. */
  undo() { return this.step(journal.undo) },
  redo() { return this.step(journal.redo) },
  step(f) {
    const id = f()
    this.changed()
    return id
  },

  changed() {
    if (stored === edits && last) before = itemsOf(last)
    compare()
    edits++
    this.look()
    clearTimeout(timer)
    timer = setTimeout(() => this.flush(), 300)
  },

  /** Whether the database has all changes to the outline. Moving the cursor is
      none. */
  get clean() { return stored === edits || (!!last && itemsOf(last) === before) },
  look() { if (clean !== this.clean) { clean = !clean; this.onClean() } },
  onClean: () => {},

  async flush() {
    if (!outlines.current) return // it was deleted
    clearTimeout(timer)
    if (stored === edits) return
    const now = edits
    try {
      this.saveView()
      if (await journal.save()) {
        if (!this.backup.changed) {
          this.backup.changed = true
          if (!this.backup.since) this.backup.since = Date.now()
          this.saveBackup()
        }
        if (fresh) { fresh = false; navigator.storage?.persist?.() }
      }
      stored = Math.max(stored, now)
      this.look()
      report(null)
    } catch (e) { report(e) }
  },
  saveView() {
    const state = this.state()
    localStorage.setItem(VIEW, JSON.stringify({ zoom: core.zoomIndex(state), hideDone: core.view(state).hideDone }))
  },

  /** Takes over what other tabs stored. */
  pull: () => journal.pull(),

  /** Saves before the page is hidden or closed, when there may be no time to wait. */
  async leave() {
    if (stored === edits || !outlines.current) return
    let done = () => {}
    try { this.saveView(); done = journal.note() } catch (e) { console.error(e) }
    await this.flush()
    if (!failed) done()
  },

  /** Whether everything is in the browser's storage. */
  get safe() { return stored === edits && !failed && this.damaged === null },
  get failed() { return failed },

  owner: false, // whether this tab is the one that notes the passing time
  /** Older versions kept a part of the time here and not in the outline. */
  oldTimer() { const { last, pending } = readJson(TIMER); return last > 0 ? { last, pending: pending ?? 0 } : null },
  async dropOldTimer() {
    await this.flush()
    if (this.safe) try { localStorage.removeItem(TIMER) } catch { /* it has no effect any more */ }
  },

  saveBackup() { try { localStorage.setItem(BACKUP, JSON.stringify(this.backup)) } catch { /* the outline matters more */ } },
  async backedUp() {
    await this.flush()
    Object.assign(this.backup, { last: Date.now(), since: Date.now(), changed: false })
    this.saveBackup()
  },
  /** Encrypts what is in this browser, or the reverse, see journal.js. */
  async convert(vault, state) {
    if (vault) keys.hold(vault.id, vault.key)
    await journal.drive.convert(vault, state)
    // Copies in readable form from older versions, and of damaged data.
    if (vault) for (const key of [OUTLINE, MOVED, DAMAGED]) localStorage.removeItem(key)
  },
  decline() { this.backup.declined = Date.now(); this.saveBackup() },
  setEvery(ms) { this.backup.every = ms; this.saveBackup() },
  backupDue() {
    const b = this.backup
    return core.backupDue(Date.now(), b.since, b.declined, b.every, b.changed)
  },
}

document.addEventListener('visibilitychange', () => {
  if (!document.hidden && store.state() && !failed) journal.pull().catch(console.error)
})

addEventListener('storage', e => {
  if (e.key === BACKUP) Object.assign(store.backup, readJson(BACKUP))
  if (e.key === OUTLINE) store.onLate()
})

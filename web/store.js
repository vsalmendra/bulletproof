// Browser storage: the outline, what was on screen, and when it was last
// backed up.
import * as core from './core.js'
import { command as cmd } from './core.js'

const OUTLINE = 'bulletproof.outline'
const VIEW = 'bulletproof.view'
const BACKUP = 'bulletproof.backup'
const TIMER = 'bulletproof.timer' // from older versions
const DAMAGED = 'bulletproof.damaged'
const DAY = 86400000

const readJson = key => {
  try { return JSON.parse(localStorage.getItem(key)) ?? {} } catch { return {} }
}

let current = null // the state to save
let dirty = false
let written = null // the text that is in storage
let timer = 0
let failed = false

// An outline without the note of when the page was last open.
const SEEN = / _meta-own-seen="(\d*)"/g
const still = text => text?.replace(SEEN, '')

export const store = {
  choices: [['Every day', DAY], ['Every week', 7 * DAY], ['Every month', 30 * DAY], ['Never', 0]],
  // `since` is the time of the last backup, or of the first change without one.
  backup: { every: 7 * DAY, last: 0, since: 0, declined: 0, changed: false, ...readJson(BACKUP) },
  damaged: null,
  onFail: () => {},
  onOther: () => {},
  onSeen: () => {},

  /** The saved state, or a new one. */
  open() {
    let text = null
    try { text = localStorage.getItem(OUTLINE) } catch { /* reported when saving */ }
    let state = null
    if (text !== null) {
      try { state = core.load(text) } catch (e) { console.error(e) }
      if (!state) {
        this.damaged = text
        try { localStorage.setItem(DAMAGED, text) } catch { /* it stays in memory */ }
      }
    }
    written = text
    if (!state) return core.fresh()
    const view = readJson(VIEW)
    if (view.hideDone) state = core.step(state, cmd.toggleHideDone())
    // Items are numbered by position when they are loaded.
    if (Number.isInteger(view.zoom) && view.zoom >= 0) state = core.step(state, cmd.zoomTo(view.zoom))
    return state
  },

  changed(state) {
    current = state
    dirty = true
    clearTimeout(timer)
    timer = setTimeout(() => this.flush(), core.count(state) > 3000 ? 1500 : 300)
  },

  flush() {
    clearTimeout(timer)
    if (!dirty) return
    try {
      const text = core.save(current)
      if (text !== written) {
        localStorage.setItem(OUTLINE, text)
        const first = written === null
        written = text
        if (!this.backup.changed) {
          this.backup.changed = true
          if (!this.backup.since) this.backup.since = Date.now()
          this.saveBackup()
        }
        if (first) navigator.storage?.persist?.()
      }
      localStorage.setItem(VIEW, JSON.stringify({ zoom: core.zoomIndex(current), hideDone: core.view(current).hideDone }))
      dirty = false
      if (failed) { failed = false; this.onFail(false) }
    } catch (e) {
      console.error(e)
      failed = true
      this.onFail(true)
    }
  },

  /** Whether everything is in the browser's storage. */
  get safe() { return !dirty && !failed && this.damaged === null },

  owner: false, // whether this tab is the one that notes the passing time
  /** Older versions kept a part of the time here and not in the outline. */
  oldTimer() { const { last, pending } = readJson(TIMER); return last > 0 ? { last, pending: pending ?? 0 } : null },
  dropOldTimer() {
    this.flush()
    if (this.safe) try { localStorage.removeItem(TIMER) } catch { /* it has no effect any more */ }
  },

  saveBackup() { try { localStorage.setItem(BACKUP, JSON.stringify(this.backup)) } catch { /* the outline matters more */ } },
  backedUp() {
    this.flush()
    Object.assign(this.backup, { last: Date.now(), since: Date.now(), changed: false })
    this.saveBackup()
  },
  decline() { this.backup.declined = Date.now(); this.saveBackup() },
  setEvery(ms) { this.backup.every = ms; this.saveBackup() },
  backupDue() {
    const b = this.backup
    return core.backupDue(Date.now(), b.since, b.declined, b.every, b.changed)
  },
}

addEventListener('pagehide', () => store.flush())
document.addEventListener('visibilitychange', () => { if (document.hidden) store.flush() })

// Another tab saved. Show its version, unless this tab has newer changes.
addEventListener('storage', e => {
  if (e.key === BACKUP) Object.assign(store.backup, readJson(BACKUP))
  if (e.key !== OUTLINE || e.newValue === null || e.newValue === written) return
  if (dirty && current && core.save(current) !== written) return store.flush()
  if (still(e.newValue) === still(written)) {
    // Only time has passed there, so this tab keeps its undo history.
    written = e.newValue
    const at = [...written.matchAll(SEEN)].at(-1)
    if (at) store.onSeen(Number(at[1]))
    return
  }
  let state = null
  try { state = core.load(e.newValue) } catch (error) { console.error(error) }
  if (!state) return
  written = e.newValue
  store.onOther(state)
})

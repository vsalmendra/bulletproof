// Keeps the log of changes in the browser's database. What a change is, and
// how changes are put together, is decided in the Dafny code. This file moves
// them to and from the database.
//
// `changes` has the changes by number, each with the new versions of the
// bullets that it touched. `checkpoints` has whole outlines, by the number of
// the last change that is in them. Entries are added and removed, and never
// changed. `drive` has an entry about what is on Google Drive, and the undo
// history of each tab.
//
// If the outline is encrypted, entries have a `box` in place of what is in them.
// Each is tied to its place, so that they cannot be swapped. The change from
// one to the other gives the database a new version, which closes it in all
// other tabs, so none of them goes on in the old way.
import { mineOnly } from './side.js'
import * as log from './log.js'
import { fromBase64, toBase64 } from './vault.js'

const STATE = 'state'
const VAULT = 'vault' // what is stored about the encryption, if there is any
const SESSION = mineOnly('bulletproof.steps.name') // names the undo history of this tab
const MAX = 200 // steps that can be undone

const result = r => new Promise((yes, no) => { r.onsuccess = () => yes(r.result); r.onerror = () => no(r.error) })
const finished = t => new Promise((yes, no) => {
  t.oncomplete = () => yes()
  t.onabort = t.onerror = () => no(t.error ?? new Error('The database refused a change'))
})
const after = n => IDBKeyRange.lowerBound(n, true)

function openDatabase(name, version) {
  const r = indexedDB.open(name, version)
  r.onupgradeneeded = e => {
    if (e.oldVersion) return
    r.result.createObjectStore('changes', { keyPath: 'n' })
    r.result.createObjectStore('checkpoints', { keyPath: 'n' })
    r.result.createObjectStore('drive')
  }
  return result(r)
}

// A number for this tab that no other tab or device has.
function newTab() {
  const [a, b] = crypto.getRandomValues(new Uint32Array(2))
  return (a % 0x200000) * 0x100000000 + b
}

/** What `page` has to offer: `changes()`, what happened since the last call, as
    pairs of a kind and the outline after it, the last one being as it is now;
    `show(items, again)`, which shows another version of it at once. `again`
    gives the new number of an item. `quiet()` waits until that disturbs
    nothing. `seen(plain, find)` is asked whether a change by another tab only
    notes the time, and takes it over if so. `changed()` is called when there
    are new entries. `closed()` is called when another tab changed the
    encryption, and the page has to be loaded again. `name` is that of the database, and what the names of the
    rest start with. With `quiet` nobody sees the outline, and there is no undo. */
export function makeJournal(page, name, { quiet = false } = {}) {
  const TAIL = `${name}.tail.`
  const STEPS = mineOnly(`${name}.steps`) // the last steps, if the page closed before they were stored
  const tab = newTab()
  let db = null
  let stored = log.start(tab) // what is in the database, as far as this tab knows
  let shown = stored // the same with what this page changed since then
  let out = null // the change between them, or null
  let head = 0 // the last change in `stored`
  let own = 0 // the last one that did not come from Google Drive
  let flying = null // the change that is being stored now
  let flyingSteps = [] // and the steps of the undo history
  let changes = 0, versions = 0, size = 0 // since the last checkpoint, and in all
  let queue = Promise.resolve()
  let others = null
  let vault = null // the open vault, see vault.js, or null if nothing is encrypted

  const placeOf = (...what) => [name, ...what].join(' ')
  /** What is stored for some versions. `kind` is 'change' or 'checkpoint'. */
  const pack = (kind, { versions, ...c }) => vault ? { ...c, box: vault.seal(placeOf(kind, c.n), versions) } : { ...c, versions }
  /** Entries as they were before that. What cannot be read has no versions. */
  const unpack = (kind, list) => list.map(e => {
    if (!vault) return e
    const { box, ...c } = e
    try { return { ...c, versions: vault.open(placeOf(kind, c.n), box) } } catch (x) { console.error(x); return { ...e, versions: null } }
  })
  const changesIn = async (all, range) => unpack('change', await result(all.getAll(range)))
  const checkpointsIn = async (points, range) => unpack('checkpoint', await result(points.getAll(range)))
  /** The same for texts in the storage that needs no waiting. */
  const packText = (what, value) => JSON.stringify(vault ? { box: toBase64(vault.seal(placeOf(what), value)) } : value)
  function unpackText(what, text) {
    const value = JSON.parse(text)
    if (!value?.box) return value
    if (!vault) throw new Error('This is encrypted')
    return vault.open(placeOf(what), fromBase64(value.box))
  }

  /** One thing at a time. */
  const inTurn = f => { const r = queue.then(f); queue = r.catch(() => {}); return r }

  /** Does something in one transaction, which counts as a whole or not at all. */
  async function inOne(f, mode = 'readwrite') {
    const t = db.transaction(['changes', 'checkpoints', 'drive'], mode)
    const end = finished(t)
    end.catch(() => {}) // it is reported below
    const r = await f(t.objectStore('changes'), t.objectStore('checkpoints'), t.objectStore('drive'))
    await end
    return r
  }
  const lastKey = async s => (await result(s.openKeyCursor(null, 'prev')))?.key ?? 0

  /** The changes after `head`, with the checkpoints if some of them are gone. */
  async function news(all, points) {
    const list = await changesIn(all, after(head))
    if (list.length ? log.follows(head, list[0].n) : await lastKey(points) <= head) return list
    return [...await checkpointsIn(points, after(head)), ...list]
  }

  const count = list => { for (const c of list) { changes++; versions += c.versions.length } }
  const lastOwn = list => list.reduce((n, c) => c.drive ? n : Math.max(n, c.n), own)
  const readAll = list => log.join(list.map(c => log.read(c.versions)).filter(Boolean))

  // ----- Undo -----

  // What each command changed. Those from `at` on were undone. The page has its
  // own history, which is faster, for as long as nothing else changes the
  // outline. `at` moves along with it.
  let steps = [], at = 0
  let session = null // the name of the history in the database
  let touched = new Set() // the steps that are not stored yet
  let turns = 0 // counts all changes to the history
  let number = 0 // of the first step, because old ones are dropped

  function remember(kind, step) {
    turns++
    if (kind === 'undo') at = Math.max(0, at - 1)
    else if (kind === 'redo') at = Math.min(steps.length, at + 1)
    else if (kind === 'step') {
      steps.length = at
      steps.push(step)
      at++
      touched.add(number + at - 1)
      if (steps.length > MAX) { steps.shift(); at--; number++ }
    } else if (kind === 'more' && at) {
      steps.length = at
      steps[at - 1] = log.both(steps[at - 1], step)
      touched.add(number + at - 1)
    }
  }

  const add = change => { if (change.length) out = out ? log.join([out, change]) : change }
  /** Takes over what happened on the page. */
  function note() {
    for (const [kind, items] of page.changes()) {
      const next = log.save(shown, items)
      remember(kind, log.stepOf(shown, next.change))
      add(next.change)
      shown = next.log
    }
  }

  /** Takes the last step back, or does it again. For when the page has no
      history of its own, after it was opened or something else changed the
      outline. Gives the number of an item that changed, or null. */
  function takeBack(again) {
    note()
    while (again ? at < steps.length : at > 0) {
      const step = steps[again ? at : at - 1], change = log.takeBack(shown, step, again)
      at += again ? 1 : -1
      turns++
      if (!change.length) continue // others changed all of it
      const before = shown, next = log.open(log.receive(shown, change))
      add(change)
      shown = next.log
      page.show(next.items, id => log.again(before, shown, id))
      return log.write(change).filter(v => !v.gone).map(v => log.numberOf(shown, v.id)).find(n => n !== null) ?? null
    }
    return null
  }

  /** Some steps, by number, as they are now. */
  const plainSteps = list => [...new Set(list)].filter(n => n >= number && n < number + steps.length)
    .map(n => ({ n, edits: log.writeStep(steps[n - number]) }))
  /** Stores the steps that are new, in the same transaction as the change. */
  function keepSteps(drive, list) {
    for (const s of list) drive.put(vault ? { box: vault.seal(placeOf('undo', session, s.n), s.edits) } : s.edits, ['undo', session, s.n])
    drive.put({ number, at, length: steps.length, time: Date.now() }, ['undo', session])
    drive.delete(IDBKeyRange.bound(['undo', session, -1], ['undo', session, number], false, true))
  }

  /** Finds the history of this tab from before a reload. */
  async function findSteps() {
    const WEEK = 7 * 86400000
    let late = null
    try {
      session = sessionStorage.getItem(SESSION)
      late = unpackText('steps', sessionStorage.getItem(STEPS))
      sessionStorage.removeItem(STEPS)
      if (!session) sessionStorage.setItem(SESSION, session = String(tab))
    } catch { session ??= String(tab) }
    const [head, list] = await inOne(async (all, points, drive) => {
      // Those of tabs that were closed go after a week.
      const heads = IDBKeyRange.bound(['undo'], ['undo', []])
      for (const key of await result(drive.getAllKeys(heads))) {
        if (key.length === 2 && key[1] !== session && Date.now() - (await result(drive.get(key))).time > WEEK) drive.delete(IDBKeyRange.bound(key, [...key, []]))
      }
      const mine = IDBKeyRange.bound(['undo', session, 0], ['undo', session, []])
      const keys = await result(drive.getAllKeys(mine)), values = await result(drive.getAll(mine))
      return [await result(drive.get(['undo', session])), new Map(keys.map((k, i) => [k[2], vault ? vault.open(placeOf('undo', session, k[2]), values[i].box) : values[i]]))]
    })
    const last = late?.head ?? head
    if (!last) return
    for (const s of late?.steps ?? []) list.set(s.n, s.edits)
    const found = Array.from({ length: last.length }, (_, i) => list.has(last.number + i) ? log.readStep(list.get(last.number + i)) : null)
    if (found.includes(null)) return // some are missing, so none can be trusted
    steps = found
    at = last.at
    number = last.number
    for (const s of late?.steps ?? []) touched.add(s.n)
  }

  // ----- Storing -----

  /** Puts what others wrote and what was written here together. */
  async function absorb(list) {
    const theirs = readAll(list)
    const taken = page.seen(list.flatMap(c => c.versions), id => log.find(stored, id))
    if (!taken) await page.quiet()
    if (taken) shown = log.receive(shown, theirs)
    else {
      note()
      const mine = shown, all = log.yieldTo(stored, theirs, out ?? log.read([])), next = log.open(all.log)
      shown = next.log
      out = all.change.length ? all.change : null
      page.show(next.items, id => log.again(mine, shown, id))
    }
    stored = log.receive(stored, theirs)
    head = Math.max(head, ...list.map(c => c.n))
    own = lastOwn(list)
    count(list)
    page.changed()
  }

  /** Stores what changed. Only one tab can add the change that comes next: the
      database lets one in at a time, and a tab that did not know the last one
      takes it over first. */
  let kept = 0 // the value of `turns` that is in the database
  async function store() {
    for (;;) {
      note()
      if (!out && turns === kept) return false
      const change = out, plain = change ? log.write(change) : []
      const turn = turns, fresh = plainSteps(touched)
      flying = change
      flyingSteps = [...touched]
      out = null
      touched = new Set()
      let list = null
      try {
        list = await inOne(async (all, points, drive) => {
          const list = change ? await news(all, points) : []
          if (list.length) return list
          if (change) all.add(pack('change', { n: head + 1, versions: plain }))
          keepSteps(drive, fresh)
          return list
        })
      } finally {
        flying = null
        flyingSteps = []
        if (!list || list.length) {
          out = !change ? out : out ? log.join([change, out]) : change
          for (const s of fresh) touched.add(s.n)
        }
      }
      if (!list.length) {
        kept = turn
        if (!change) return false
        own = ++head
        stored = log.receive(stored, change)
        count([{ versions: plain }])
        others?.postMessage(head)
        page.changed()
        return true
      }
      await absorb(list)
    }
  }

  async function pull() {
    const list = await inOne(news, 'readonly')
    if (list.length) await absorb(list)
  }

  /** Writes a checkpoint from time to time, so that opening stays fast. The one
      before is kept, with the changes after it. */
  async function tidy() {
    size = log.everything(stored).length
    if (!log.checkpointDue(changes, versions, size)) return
    const n = head, whole = log.write(log.everything(stored))
    await inOne(async (all, points, drive) => {
      const last = await lastKey(points), onDrive = await result(drive.get(STATE))
      if (last >= n) return
      points.add(pack('checkpoint', { n, versions: whole }))
      const old = log.purgeUpTo(last, n)
      points.delete(IDBKeyRange.upperBound(old, true))
      // What is not on Google Drive yet stays, to tell it from what is.
      all.delete(IDBKeyRange.upperBound(Math.min(old, onDrive?.on ? onDrive.up ?? 0 : old)))
    })
    changes = versions = 0
  }

  // What a tab could not store before it was closed. It goes to a storage that
  // needs no waiting, and the next tab that opens adds it. Adding a change
  // twice does no harm.
  const tails = () => {
    try { return Object.keys(localStorage).filter(k => k.startsWith(TAIL) && k !== TAIL + tab) } catch { return [] }
  }
  async function recover(keys) {
    const found = []
    for (const key of keys) {
      try {
        const text = localStorage.getItem(key)
        if (text) found.push([key, text, unpackText('tail', text).filter(v => log.read(v)?.length)])
      } catch (e) { console.error(e) }
    }
    if (!found.length) return
    await inOne(async (all, points) => {
      let n = Math.max(await lastKey(all), await lastKey(points))
      for (const [, , list] of found) for (const versions of list) all.add(pack('change', { n: ++n, versions }))
    })
    for (const [key, text] of found) if (localStorage.getItem(key) === text) localStorage.removeItem(key)
    others?.postMessage(0)
  }

  // ----- Google Drive -----

  /** Everything that is stored, as one change. */
  async function everything(all, points) {
    const list = await checkpointsIn(points), from = list.findLast(p => log.read(p.versions))
    return readAll([...from ? [from] : [], ...await changesIn(all, after(from?.n ?? 0))])
  }
  /** What is not on Google Drive yet. If that is not known, it is everything. */
  async function unsent(all, points, state) {
    const upTo = Math.max(await lastKey(all), await lastKey(points)), up = state?.up ?? null
    const list = up === null ? [] : await changesIn(all, after(up))
    const known = up !== null && (list.length ? log.follows(up, list[0].n) : upTo <= up)
    return { upTo, known, change: known ? readAll(list.filter(c => !c.drive)) : await everything(all, points) }
  }
  const isBlank = v => !v.text && !v.note && !v.meta && !v.done

  const drive = {
    /** The open vault, or null. */
    get vault() { return vault },
    /** Stores a newer list of the locked copies of the key. */
    setLocks: about => inOne((all, points, drive) => { drive.put(about, VAULT) }).then(() => { vault = { ...vault, about } }),
    /** Encrypts everything here with another vault, or stores it readable if
        that is null. It counts as a whole or not at all. `state` is what is
        known about Google Drive then. */
    convert: (next, state) => inTurn(async () => {
      while (await store()) { /* until nothing is left */ }
      // Changes that are not on Google Drive yet stay, to tell them from what is.
      const [n, whole, left] = await inOne(async (all, points) => [
        Math.max(await lastKey(all), await lastKey(points)), log.write(await everything(all, points)),
        await changesIn(all, after(state?.up ?? Number.MAX_SAFE_INTEGER)),
      ], 'readonly')
      const version = db.version + 1, was = vault
      db.close()
      try {
        db = watch(await openDatabase(name, version))
        vault = next
        await inOne(async (all, points, drive) => {
          for (const s of [all, points, drive]) s.clear()
          points.add(pack('checkpoint', { n, versions: whole }))
          for (const c of left) if (c.versions) all.add(pack('change', c))
          if (state) drive.put(state, STATE)
          if (next) drive.put(next.about, VAULT)
          // The undo history of other tabs is not kept.
          if (steps.length) keepSteps(drive, plainSteps(steps.map((_, i) => number + i)))
        })
      } catch (e) { vault = was; throw e }
      head = Math.max(head, n)
      changes = versions = 0
    }),
    /** `on`: whether to save there. `folder`: its folder. `n`: the last change
        that was read from there or written there, and `next` the name of the
        file with the one after it. `up`: the last change here that is there. */
    state: () => inOne((all, points, drive) => result(drive.get(STATE)), 'readonly'),
    set: state => inOne((all, points, drive) => { drive.put(state, STATE) }),
    /** Notes a part of it. */
    sent: more => inOne(async (all, points, drive) => { drive.put({ ...await result(drive.get(STATE)), ...more }, STATE) }),

    unsent: () => inOne(async (all, points, drive) => {
      const { upTo, change } = await unsent(all, points, await result(drive.get(STATE)))
      return { upTo, versions: log.write(change) }
    }, 'readonly'),
    everything: () => inOne(async (all, points) => log.write(await everything(all, points)), 'readonly'),
    /** The number of the last change that was made on this device. */
    get own() { return own },
    /** Whether nothing was written yet. */
    blank: () => inOne(async (all, points) => {
      const live = log.write(await everything(all, points)).filter(v => !v.gone)
      return live.length <= 1 && live.every(isBlank)
    }, 'readonly'),

    /** Adds what other devices wrote. What this one changed at the same time
        gets newer versions, so for each item the device that comes last wins. */
    async take(lists, state) {
      const theirs = log.join(lists.map(v => {
        const change = log.read(v)
        if (!change) throw new Error('A file on Google Drive is damaged')
        return change
      }))
      const versions = log.write(theirs)
      await inOne(async (all, points, drive) => {
        const was = await result(drive.get(STATE)), mine = await unsent(all, points, was)
        let n = mine.upTo
        const next = { ...was, ...state }
        const add = c => { if (c.versions.length) all.add(pack('change', { n: ++n, ...c })) }
        add({ versions, drive: true })
        if (mine.known) {
          // Versions that are there already are this device's own.
          const there = new Set(versions.map(v => `${v.id} ${v.n} ${v.tab}`))
          const left = log.write(mine.change).filter(v => !there.has(`${v.id} ${v.n} ${v.tab}`))
          const renewed = log.write(log.yieldTo(log.start(tab), theirs, log.read(left)).change)
          add({ versions: renewed.filter((v, i) => v.n !== left[i].n) })
          if (!left.length) next.up = n
        } else {
          // An outline in which nothing was written yet does not add its line.
          const live = log.write(mine.change).filter(v => !v.gone)
          if (live.length <= 1 && live.every(isBlank) && versions.some(v => !v.gone)) {
            add({ versions: live.map(v => ({ id: v.id, n: v.n + 1, tab, gone: true })), drive: true })
            next.up = n
          }
        }
        drive.put(next, STATE)
      })
      others?.postMessage(0)
      await inTurn(pull)
    },
  }

  /** Lets go of the database when another tab needs that. */
  function watch(db) {
    db.onversionchange = e => { db.close(); if (e.newVersion) page.closed?.() }
    return db
  }

  return {
    drive,
    close() { others?.close(); db?.close() },
    /** What is stored about the encryption, or null. This comes before `open`. */
    async locks() {
      db = watch(await openDatabase(name))
      return await inOne((all, points, drive) => result(drive.get(VAULT)), 'readonly') ?? null
    },
    /** Reads and writes with this vault from now on. */
    use(open) { vault = open },
    /** Reads the outline, or stores the items of `first()` if there is none.
        `bad` are the entries that could not be read, if any. */
    async open(first) {
      if ('BroadcastChannel' in globalThis) others = new BroadcastChannel(name)
      const none = async (all, points) => !await lastKey(all) && !await lastKey(points)
      let created = false
      if (await inOne(none, 'readonly')) {
        const versions = log.write(log.save(stored, first()).change)
        created = await inOne(async (all, points) => {
          if (!await none(all, points)) return false // another tab was faster
          points.add(pack('checkpoint', { n: 1, versions }))
          return true
        })
      }
      await recover(tails())

      const [points, list] = await inOne(async (all, points) => [await checkpointsIn(points), await changesIn(all)], 'readonly')
      // The newest checkpoint that can be read, and what came after it.
      own = lastOwn(list)
      const parts = [], bad = []
      while (points.length) {
        const p = points.pop(), whole = log.read(p.versions)
        head = Math.max(head, p.n)
        if (whole) { parts.push(whole); points.length = 0; list.splice(0, list.filter(c => c.n <= p.n).length) }
        else bad.push(p)
      }
      for (const c of list) {
        const change = log.read(c.versions)
        if (change) parts.push(change)
        else bad.push(c)
        head = Math.max(head, c.n)
      }
      count(list)
      stored = log.receive(stored, log.join(parts))
      const read = log.open(stored)
      shown = read.log
      if (!quiet) try { await findSteps() } catch (e) { console.error(e) } // the outline matters more

      others?.addEventListener('message', () => { inTurn(pull).catch(console.error) })
      if (!quiet) addEventListener('storage', e => {
        // Another tab was hidden or closed. If it cannot store its last change,
        // this one does it.
        if (!e.key?.startsWith(TAIL) || !e.newValue) return
        setTimeout(() => {
          if (localStorage.getItem(e.key) === e.newValue) inTurn(async () => { await recover([e.key]); await pull() }).catch(console.error)
        }, 1500)
      })
      return { items: read.items, bad, created }
    },

    /** Puts a checkpoint in the place of entries that cannot be read. */
    repair: bad => inTurn(() => inOne(async (all, points) => {
      if (Math.max(await lastKey(all), await lastKey(points)) !== head) return // next time
      for (const b of bad) { points.delete(b.n); if (b.n < head) all.delete(b.n) }
      points.put(pack('checkpoint', { n: head, versions: log.write(log.everything(stored)) }))
    })),

    /** Stores what changed since the last time. True if there was something. */
    save: () => inTurn(async () => {
      const wrote = await store()
      if (wrote) try { await tidy() } catch (e) { console.error(e) } // the change is stored anyway
      return wrote
    }),
    /** For when the page has no history of its own. */
    undo: () => takeBack(false),
    redo: () => takeBack(true),
    /** Takes over what other tabs stored. */
    pull: () => inTurn(pull),

    /** Notes what is not stored yet, without waiting, because the page may be
        closed. Returns a function that removes the note. */
    note() {
      note()
      try {
        const head = { number, at, length: steps.length }
        if (turns !== kept) sessionStorage.setItem(STEPS, packText('steps', { head, steps: plainSteps([...flyingSteps, ...touched]) }))
      } catch (e) { console.error(e) } // it is only for undo
      const list = [flying, out].filter(Boolean).map(log.write)
      if (!list.length) return () => {}
      const text = packText('tail', list)
      localStorage.setItem(TAIL + tab, text)
      return () => { if (localStorage.getItem(TAIL + tab) === text) localStorage.removeItem(TAIL + tab) }
    },
  }
}

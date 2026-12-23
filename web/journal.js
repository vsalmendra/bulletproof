// Keeps the log of changes in the browser's database. What a change is, and
// how changes are put together, is decided in the Dafny code. This file moves
// them to and from the database.
//
// `changes` has the changes by number, each with the new versions of the
// bullets that it touched. `checkpoints` has whole outlines, by the number of
// the last change that is in them. Entries are added and removed, and never
// changed. `drive` has one entry, about what is on Google Drive.
import * as log from './log.js'

const NAME = 'bulletproof'
const TAIL = 'bulletproof.tail.'
const STATE = 'state'

const result = r => new Promise((yes, no) => { r.onsuccess = () => yes(r.result); r.onerror = () => no(r.error) })
const finished = t => new Promise((yes, no) => {
  t.oncomplete = () => yes()
  t.onabort = t.onerror = () => no(t.error ?? new Error('The database refused a change'))
})
const after = n => IDBKeyRange.lowerBound(n, true)

function openDatabase() {
  const r = indexedDB.open(NAME, 1)
  r.onupgradeneeded = () => {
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

/** What `page` has to offer: `items()`, the outline as it is now, and
    `show(items, again)`, which shows another version of it at once. `again`
    gives the new number of an item. `quiet()` waits until that disturbs
    nothing. `seen(plain, find)` is asked whether a change by another tab only
    notes the time, and takes it over if so. `changed()` is called when there
    are new entries. */
export function makeJournal(page) {
  const tab = newTab()
  let db = null
  let stored = log.start(tab) // what is in the database, as far as this tab knows
  let head = 0 // the last change in `stored`
  let flying = null // the change that is being stored now, and the log with it
  let changes = 0, versions = 0, size = 0 // since the last checkpoint, and in all
  let queue = Promise.resolve()
  let others = null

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
    const list = await result(all.getAll(after(head)))
    if (list.length ? log.follows(head, list[0].n) : await lastKey(points) <= head) return list
    return [...await result(points.getAll(after(head))), ...list]
  }

  const count = list => { for (const c of list) { changes++; versions += c.versions.length } }
  const readAll = list => log.join(list.map(c => log.read(c.versions)).filter(Boolean))

  /** Puts what others wrote and what was written here together. */
  async function absorb(list) {
    const theirs = readAll(list)
    const taken = page.seen(list.flatMap(c => c.versions), id => log.find(stored, id))
    if (!taken) await page.quiet()
    const next = log.receive(stored, theirs)
    if (!taken) {
      const mine = log.save(stored, page.items())
      const shown = log.open(log.yieldTo(stored, theirs, mine.change).log)
      page.show(shown.items, id => log.again(mine.log, shown.log, id))
      stored = log.behind(next, shown.log)
    } else stored = next
    head = Math.max(head, ...list.map(c => c.n))
    count(list)
    page.changed()
  }

  /** Stores what changed. Only one tab can add the change that comes next: the
      database lets one in at a time, and a tab that did not know the last one
      takes it over first. */
  async function store() {
    for (;;) {
      const next = log.save(stored, page.items())
      if (!next.change.length) { stored = next.log; return false }
      const plain = log.write(next.change)
      flying = { plain, log: next.log }
      let list
      try {
        list = await inOne(async (all, points) => {
          const list = await news(all, points)
          if (!list.length) all.add({ n: head + 1, versions: plain })
          return list
        })
      } finally { flying = null }
      if (!list.length) {
        head++
        stored = next.log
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
      points.add({ n, versions: whole })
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
        if (text) found.push([key, text, JSON.parse(text).filter(v => log.read(v)?.length)])
      } catch (e) { console.error(e) }
    }
    if (!found.length) return
    await inOne(async (all, points) => {
      let n = Math.max(await lastKey(all), await lastKey(points))
      for (const [, , list] of found) for (const versions of list) all.add({ n: ++n, versions })
    })
    for (const [key, text] of found) if (localStorage.getItem(key) === text) localStorage.removeItem(key)
    others?.postMessage(0)
  }

  // ----- Google Drive -----

  /** Everything that is stored, as one change. */
  async function everything(all, points) {
    const list = await result(points.getAll()), from = list.findLast(p => log.read(p.versions))
    return readAll([...from ? [from] : [], ...await result(all.getAll(after(from?.n ?? 0)))])
  }
  /** What is not on Google Drive yet. If that is not known, it is everything. */
  async function unsent(all, points, state) {
    const upTo = Math.max(await lastKey(all), await lastKey(points)), up = state?.up ?? null
    const list = up === null ? [] : await result(all.getAll(after(up)))
    const known = up !== null && (list.length ? log.follows(up, list[0].n) : upTo <= up)
    return { upTo, known, change: known ? readAll(list.filter(c => !c.drive)) : await everything(all, points) }
  }
  const isBlank = v => !v.text && !v.note && !v.meta && !v.done

  const drive = {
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
        const add = c => { if (c.versions.length) all.add({ n: ++n, ...c }) }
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

  return {
    drive,
    /** Reads the outline, or stores the items of `first()` if there is none.
        `bad` are the entries that could not be read, if any. */
    async open(first) {
      db = await openDatabase()
      db.onversionchange = () => db.close()
      if ('BroadcastChannel' in globalThis) others = new BroadcastChannel(NAME)
      const none = async (all, points) => !await lastKey(all) && !await lastKey(points)
      let created = false
      if (await inOne(none, 'readonly')) {
        const versions = log.write(log.save(stored, first()).change)
        created = await inOne(async (all, points) => {
          if (!await none(all, points)) return false // another tab was faster
          points.add({ n: 1, versions })
          return true
        })
      }
      await recover(tails())

      const [points, list] = await inOne(async (all, points) => [await result(points.getAll()), await result(all.getAll())], 'readonly')
      // The newest checkpoint that can be read, and what came after it.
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
      const shown = log.open(log.receive(stored, log.join(parts)))
      stored = shown.log

      others?.addEventListener('message', () => { inTurn(pull).catch(console.error) })
      addEventListener('storage', e => {
        // Another tab was hidden or closed. If it cannot store its last change,
        // this one does it.
        if (!e.key?.startsWith(TAIL) || !e.newValue) return
        setTimeout(() => {
          if (localStorage.getItem(e.key) === e.newValue) inTurn(async () => { await recover([e.key]); await pull() }).catch(console.error)
        }, 1500)
      })
      return { items: shown.items, bad, created }
    },

    /** Puts a checkpoint in the place of entries that cannot be read. */
    repair: bad => inTurn(() => inOne(async (all, points) => {
      if (Math.max(await lastKey(all), await lastKey(points)) !== head) return // next time
      for (const b of bad) { points.delete(b.n); if (b.n < head) all.delete(b.n) }
      points.put({ n: head, versions: log.write(log.everything(stored)) })
    })),

    /** Stores what changed since the last time. True if there was something. */
    save: () => inTurn(async () => {
      const wrote = await store()
      if (wrote) try { await tidy() } catch (e) { console.error(e) } // the change is stored anyway
      return wrote
    }),
    /** Takes over what other tabs stored. */
    pull: () => inTurn(pull),

    /** Notes what is not stored yet, without waiting, because the page may be
        closed. Returns a function that removes the note. */
    note() {
      const { change } = log.save(flying?.log ?? stored, page.items())
      const list = [flying?.plain, change.length ? log.write(change) : null].filter(Boolean)
      if (!list.length) return () => {}
      const text = JSON.stringify(list)
      localStorage.setItem(TAIL + tab, text)
      return () => { if (localStorage.getItem(TAIL + tab) === text) localStorage.removeItem(TAIL + tab) }
    },
  }
}

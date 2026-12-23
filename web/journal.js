// Keeps the log of changes in the browser's database. What a change is, and
// how changes are put together, is decided in the Dafny code. This file moves
// them to and from the database.
//
// `changes` has the changes by number, each with the new versions of the
// bullets that it touched. `checkpoints` has whole outlines, by the number of
// the last change that is in them. Entries are added and removed, and never
// changed.
import * as log from './log.js'

const NAME = 'bulletproof'
const TAIL = 'bulletproof.tail.'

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
    r.result.createObjectStore('drive') // for saving to Google Drive, not used yet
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
    notes the time, and takes it over if so. */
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
    const t = db.transaction(['changes', 'checkpoints'], mode)
    const end = finished(t)
    end.catch(() => {}) // it is reported below
    const r = await f(t.objectStore('changes'), t.objectStore('checkpoints'))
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
    await inOne(async (all, points) => {
      const last = await lastKey(points)
      if (last >= n) return
      points.add({ n, versions: whole })
      const old = log.purgeUpTo(last, n)
      points.delete(IDBKeyRange.upperBound(old, true))
      all.delete(IDBKeyRange.upperBound(old))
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

  return {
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

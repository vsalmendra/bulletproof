// Saves the log of changes to Google Drive, and takes over what other devices
// saved there.
//
// A folder has numbered files, which are never edited: `change 7.json`, and now
// and then `checkpoint 7.json` with everything up to change 7. Each file has
// the id of the file with the next change. Google accepts an id once, so only
// one device can write the next change. The others read it first, and then try
// the one after it. In case Google ever accepts an id from two devices at the
// same moment, each device reads the files again that it just wrote or read.
//
// To encrypt an outline, or the reverse, it moves to a new folder. There all
// files are encrypted, or none. The last file of the old folder says where the
// outline is now. It has the number of the next change, so nobody can add one
// after it. Vault.dfy has the order of the steps, and proves that nothing is
// lost. An encrypted folder also has the locked copies of the key, `keys 1.json`.
import * as core from './core.js'
import * as log from './log.js'
import { DriveError, getAccess, makeDrive, toWas, tokens, wasIn } from './google.js'
import { makeJournal } from './journal.js'
import { NAME, baseOf, folderName, nameOf, neutralName, outlines } from './outlines.js'
import { fromBase64, hiddenName, isSealed, keys, makeVault, meet, nextStep, sealName, toBase64 } from './vault.js'

const FORMAT = 1 // of readable files
const SEALED = 2 // of encrypted ones, and of the last file of a folder
const SOON = 4000 // after a change, so that typing makes few files
const OFTEN = 30000 // between looks for the changes of others
const DAY = 86400000
const AGAIN = 60000 // until a second look, in case a list from Google was not complete
const KEEP = 30 * DAY // how long files stay that a checkpoint has made unnecessary

const keyOf = id => `${baseOf(id)}.sync`
/** What all tabs know about an outline: `state`, `message`, `waiting`, which
    tells whether there are changes that are not on Google Drive, `at`, the time
    when everything was there, and `up`, the last change here that is there. */
export const statusOf = id => { try { return JSON.parse(localStorage.getItem(keyOf(id))) ?? {} } catch { return {} } }

/** The work for one outline. `data` is the part of its journal about Google
    Drive, `flush()` stores what is only on the page so far, and `share()` notes
    how it goes. `convert` is that of the store, for the open outline. */
function makeWork(id, data, flush, share, convert) {
  const entry = () => outlines.find(id) ?? { account: '', folder: '' }
  const token = () => tokens.of(entry().account)
  const drive = makeDrive(token)
  let looked = 0 // when all files were listed

  const parse = f => {
    const m = /^(change|checkpoint) (\d+)\.json$/.exec(f.name)
    return m && { id: f.id, whole: m[1] === 'checkpoint', n: Number(m[2]), at: Date.parse(f.createdTime) }
  }
  const placeOf = (folder, kind, { n, next, key }) => ['file', folder, kind, n, next, key].join(' ')
  /** The content of a new file. `kind` is 'change' or 'checkpoint'. */
  const wrap = (vault, folder, kind, about, content) => isSealed(vault?.id ?? '')
    ? { format: SEALED, ...about, box: toBase64(vault.seal(placeOf(folder, kind, about), content)) }
    : { format: content.moved ? SEALED : FORMAT, ...about, ...content }
  function unwrap(vault, folder, kind, file) {
    if (file.format > SEALED) throw new DriveError('other', 'A newer version of this page saved to Google Drive. Reload the page.')
    if (!vault && !file.box) return file
    try {
      const { box, ...about } = file
      return { ...about, ...vault.open(placeOf(folder, kind, about), fromBase64(box)) }
    } catch (e) {
      console.error(e)
      throw new DriveError('other', 'A file on Google Drive is damaged.')
    }
  }
  /** A file of this outline. If it is the last one of its folder, the outline
      goes on in another one. */
  function check(file, kind = 'change') {
    const e = entry(), r = unwrap(data.vault, e.folder, kind, file)
    if (r.moved) {
      if (outlines.all.some(x => x.account === e.account && x.folder === r.moved)) throw new DriveError('gone', 'This outline is in the list twice.')
      outlines.change(id, { folder: r.moved, main: false, old: [...e.old ?? [], e.folder] })
      throw new DriveError('moved', 'This outline is in another folder now.')
    }
    return r
  }

  // ----- The locked copies of the key -----

  const keysIn = files => files.map(f => ({ id: f.id, n: Number(/^keys (\d+)\.json$/.exec(f.name)?.[1] ?? 0) })).filter(f => f.n).sort((a, b) => b.n - a.n)
  const filesIn = folder => drive.list(`'${folder}' in parents and trashed=false`)
  const writeKeys = async (folder, about) => drive.write({ id: await drive.newName(), name: `keys ${about.n}.json`, parents: [folder] }, { format: SEALED, about })
  /** The newest list of them on Google Drive. */
  async function locks(files) {
    const [f] = keysIn(files ?? await filesIn(entry().folder)), about = f && (await drive.read(f.id))?.about
    if (!about) throw new DriveError('missing', 'The key of this outline is not on Google Drive.')
    return about
  }
  /** Changes the list, or what is stored with it, and deletes the older ones for
      good, because an old password opens them. `f` gives what is new. */
  async function changeAbout(f) {
    const { folder } = entry(), files = await filesIn(folder), about = await locks(files)
    if (about.id !== data.vault?.id) throw new DriveError('other', 'This outline has another key now.')
    const next = { ...about, ...await f(about), n: about.n + 1 }
    await writeKeys(folder, next)
    await data.setLocks(next)
    for (const old of keysIn(files)) await drive.remove(old.id)
  }
  async function changeLocks(f) {
    await enter()
    await changeAbout(async about => ({ locks: await f(about.locks) }))
  }
  /** Hides the name of the outline from Google, or shows it. */
  async function hideName(on) {
    await enter()
    await changeAbout(() => ({ name: on ? sealName(data.vault, entry().name) : undefined }))
    await enter()
  }
  /** What the folder should be called. */
  const called = (vault, folder, name) => vault?.about.name ? neutralName(folder) : folderName(name)

  const kindOf = (vault, main) => vault ? { bulletproof: 'sealed', vault: vault.id } : { bulletproof: main ? 'outline' : 'more' }

  /** Makes sure that the folder is there, and that the log knows it. Nothing is
      written anywhere else: neither to a folder that was deleted, nor to one of
      another account. */
  async function enter() {
    if (Date.now() - looked > DAY && entry().folder) {
      const folders = await drive.folders(), e = entry()
      if (e.main && !e.make) {
        // Two devices made one at the same time. Both use the older one.
        const folder = outlines.older(folders, e.folder)
        if (folder !== e.folder && !outlines.all.some(x => x.account === e.account && x.folder === folder)) outlines.change(id, { folder })
      }
      outlines.adopt(e.account, folders)
    }
    let e = entry()
    if (e.make) {
      try {
        await drive.makeFolder({ id: e.folder, name: called(data.vault, e.folder, e.name), appProperties: { ...kindOf(data.vault, e.main), first: e.make } })
      } catch (x) { if (x.kind !== 'taken') throw x } // it was made before, and the answer got lost
      if (data.vault && !keysIn(await filesIn(e.folder)).length) await writeKeys(e.folder, data.vault.about)
      outlines.change(id, { make: undefined, renamed: undefined })
    }
    let about = await drive.about(e.folder)
    const account = e.account, there = () => outlines.mayWrite(entry(), account, !!about && !about.trashed)
    if (!there()) {
      // It may be in another folder now.
      outlines.adopt(account, await drive.folders())
      about = await drive.about(entry().folder)
    }
    e = entry()
    if (!there()) throw new DriveError('gone', 'The folder of this outline is not on Google Drive any more.')
    const way = meet(data.vault?.id ?? '', about.appProperties.vault ?? '')
    if (way === 'Unlock') throw new DriveError('locked', 'This outline was encrypted on another device.')
    if (way === 'AskReadable') throw new DriveError('readable', 'This outline is not encrypted on Google Drive any more.')
    if (data.vault && (about.name === neutralName(e.folder)) !== !!data.vault.about.name) {
      // Another device may have hidden the name, or shown it.
      const now = await locks()
      if (now.id === data.vault.id && now.n > data.vault.about.n) await data.setLocks(now)
    }
    const hidden = hiddenName(data.vault)
    if (e.renamed && hidden !== null && hidden !== e.name) await changeAbout(() => ({ name: sealName(data.vault, e.name) }))
    const to = called(data.vault, e.folder, e.name)
    if (e.renamed || hidden !== null || about.name === neutralName(e.folder)) {
      if (about.name !== to) await drive.rename(e.folder, to)
      if (e.renamed) { if (entry().name === e.name) outlines.change(id, { renamed: undefined }) }
      else if (hidden !== null && hidden !== e.name) outlines.change(id, { name: hidden })
    } else if (nameOf(about.name) !== e.name) outlines.change(id, { name: nameOf(about.name) })

    const state = await data.state()
    if (state?.folder !== e.folder) {
      looked = 0
      share({ up: null, waiting: true })
      await data.set({ on: true, folder: e.folder, n: 0, next: about.appProperties.first, up: null, checkpoint: 0, versions: 0 })
    } else if (!state.on) await data.sent({ on: true })
    return about.appProperties
  }

  /** Lists the folder and takes over what is new. This is for the start, and
      once a day, because devices that were away for long need a checkpoint. */
  async function look() {
    const state = await data.state(), { folder } = state
    const all = await filesIn(folder), files = all.map(parse).filter(Boolean)
    if (data.vault && keysIn(all)[0]?.n > data.vault.about.n) {
      const about = await locks(all)
      if (about.id === data.vault.id) await data.setLocks(about)
    } else if (data.vault && !(keysIn(all)[0]?.n >= data.vault.about.n)) {
      // An older list was put back, or the newest was deleted. An old password must not work again.
      await writeKeys(folder, data.vault.about)
      for (const old of keysIn(all)) await drive.remove(old.id)
    }
    const now = Math.max(0, ...files.map(f => f.at)) // the clock here may be wrong
    for (const f of files) f.age = now - f.at
    const want = log.toRead(files, state.n), twice = log.twice(files)
    if (want.top > state.n && want.enough) {
      const found = [], todo = [...want.files]
      await Promise.all(Array.from({ length: 10 }, async () => {
        for (let f; (f = todo.pop());) {
          const file = await drive.read(f.id)
          if (!file) throw new DriveError('missing', 'A file on Google Drive is missing.')
          found.push(check(file, f.whole ? 'checkpoint' : 'change'))
        }
      }))
      const last = found.find(f => f.n === want.top)
      await data.take(found.map(f => f.versions), { n: last.n, next: last.next })
    } else if (want.top > state.n) throw new DriveError('missing', 'Files are missing in the folder on Google Drive.')
    // If two files have the same number, this device may have read only one.
    for (const f of twice) {
      const file = await drive.read(f.id)
      if (file) await data.take([check(file).versions], {})
    }
    const checkpoint = Math.max(0, ...files.filter(f => f.whole).map(f => f.n)), known = await data.state()
    // Less than what this device has seen there before.
    const old = log.older(files, known.n), since = old ? known.old ?? Date.now() : undefined
    await data.set({ ...known, checkpoint, old: since })
    if (old && Date.now() - since >= AGAIN) throw new DriveError('old', 'Google Drive has an older state of this outline than this browser.')
    looked = Date.now() - (old ? DAY - AGAIN : 0)
    return files
  }

  /** Reads the files of the last round again. If one has other content now, two
      devices wrote it at the same moment. Then this one goes on from what is
      there, and what it wrote itself is written once more. */
  async function recheck() {
    const { recheck = [] } = await data.state()
    for (const { id, key, up } of recheck) {
      const read = await drive.read(id)
      if (!read || read.key === key) continue
      const file = check(read)
      if (up !== undefined) await data.sent({ up })
      await data.take([file.versions], { n: file.n, next: file.next })
      break // what came after it is read again
    }
    if (recheck.length) await data.sent({ recheck: [] })
  }

  /** Follows the files from one to the next. */
  async function pull() {
    for (;;) {
      const state = await data.state(), read = await drive.read(state.next)
      if (!read) return
      const file = check(read)
      await data.take([file.versions], {
        n: file.n, next: file.next, versions: (state.versions ?? 0) + file.versions.length,
        recheck: [...state.recheck ?? [], ...file.key ? [{ id: state.next, key: file.key }] : []].slice(-20),
      })
    }
  }

  /** Writes what is new here. Gives the last change that is there then. */
  async function push() {
    for (;;) {
      const state = await data.state(), { upTo, versions } = await data.unsent()
      if (!versions.length) {
        if (state.up !== upTo) await data.sent({ up: upTo })
        return upTo
      }
      const n = state.n + 1, next = await drive.newName(), key = await drive.newName()
      try {
        await drive.write({ id: state.next, name: `change ${n}.json`, parents: [state.folder] }, wrap(data.vault, state.folder, 'change', { n, next, key }, { versions }))
      } catch (e) {
        if (e.kind !== 'taken') throw e
        await pull()
        if ((await data.state()).next === state.next) throw new DriveError('missing', 'A file on Google Drive is missing.')
        continue
      }
      await data.sent({
        n, next, up: upTo, versions: (state.versions ?? 0) + versions.length,
        recheck: [...state.recheck ?? [], { id: state.next, key, up: state.up ?? null }].slice(-20),
      })
    }
  }

  const writeWhole = (state, versions) => drive.newName().then(id => drive.write({ id, name: `checkpoint ${state.n}.json`, parents: [state.folder] },
    wrap(data.vault, state.folder, 'checkpoint', { n: state.n, next: state.next }, { versions })))
  /** Writes everything that is known here, after files got lost. */
  async function repair() {
    await flush()
    await enter()
    const state = await data.state()
    await writeWhole(state, await data.everything())
    await data.sent({ checkpoint: state.n, versions: 0, old: undefined })
    looked = 0
  }

  async function tidy(files) {
    const state = await data.state()
    if (log.checkpointDue(state.n - state.checkpoint, state.versions ?? 0, state.size ?? 0)) {
      const versions = await data.everything()
      await data.sent({ size: versions.length })
      if (log.checkpointDue(state.n - state.checkpoint, state.versions ?? 0, versions.length)) {
        await writeWhole(state, versions)
        await data.sent({ checkpoint: state.n, versions: 0 })
      }
    }
    // They go to the trash of Google Drive, which keeps them for another 30 days.
    for (const f of log.toRemove(files, KEEP, 200)) {
      await drive.trash(f.id)
      await new Promise(yes => setTimeout(yes, 400)) // Google asks for at most 3 a second
    }
  }

  // ----- Moving to another folder -----

  /** Encrypts the outline with a new vault, or makes it readable if that is
      null. Until the old folder is closed, the outline stays what it was, and
      the new folder is only a draft. */
  async function move(vault) {
    await round()
    const from = entry(), was = await drive.about(from.folder), folder = await drive.newName()
    let next = await drive.newName(), n = 0, copy = null, up = null
    outlines.change(id, { drafts: [...from.drafts ?? [], folder] })
    if (vault && hiddenName(data.vault) !== null) vault.about.name = sealName(vault, from.name)
    await drive.makeFolder({ id: folder, name: called(vault, folder, from.name), appProperties: { ...kindOf(vault, false), bulletproof: 'moving', first: next, ...toWas([from.folder, ...wasIn(was.appProperties)]) } })
    if (vault) await writeKeys(folder, vault.about)
    const done = { read: (await data.state()).n, copied: null, checked: null, closed: false, ready: false }
    const steps = {
      async Copy() {
        await flush()
        up = await push()
        done.read = (await data.state()).n
        const versions = await data.everything(), about = { n: n + 1, next: await drive.newName(), key: await drive.newName() }
        copy = { id: next, versions: JSON.stringify(versions) }
        await drive.write({ id: next, name: `change ${about.n}.json`, parents: [folder] }, wrap(vault, folder, 'change', about, { versions }))
        ;({ n, next } = about)
        done.copied = done.read
      },
      async Check() {
        const file = await drive.read(copy.id)
        if (!file || JSON.stringify(unwrap(vault, folder, 'change', file).versions) !== copy.versions) throw new DriveError('other', 'The new copy on Google Drive is not the same. Nothing was changed.')
        done.checked = done.copied
      },
      async Close() {
        const state = await data.state(), about = { n: state.n + 1, next: '', key: '' }
        try {
          await drive.write({ id: state.next, name: `change ${about.n}.json`, parents: [state.folder] }, wrap(data.vault, state.folder, 'change', about, { moved: folder }))
          outlines.change(id, { folder, main: false, old: [...entry().old ?? [], from.folder] })
        } catch (e) {
          if (e.kind !== 'taken') throw e
          try { await pull() } catch (e) { if (e.kind !== 'moved' || entry().folder !== folder) throw e } // the answer got lost
          if (entry().folder !== folder) {
            done.read = (await data.state()).n
            if (done.read === state.n) throw new DriveError('missing', 'A file on Google Drive is missing.')
            return
          }
        }
        await convert(vault, { on: true, folder, n, next, up, checkpoint: 0, versions: 0 })
        done.closed = true
      },
    }
    for (let step; !done.closed && (step = nextStep(done));) await steps[step]()
    looked = 0
  }

  /** Finishes what `move` began, here or on another device. The files of the old
      folder are deleted for good. The folder itself goes to the trash, in case
      the user put something of their own in it. */
  async function finish({ bulletproof }) {
    const { folder, old = [], drafts = [] } = entry()
    if (!old.length && !drafts.length && bulletproof !== 'moving') return
    let ready = bulletproof !== 'moving'
    const step = () => nextStep({ read: 0, copied: 0, checked: 0, closed: true, ready })
    if (step() === 'Announce') { await drive.mark(folder, { bulletproof: data.vault ? 'sealed' : 'more' }); ready = true }
    for (const was of old) {
      if (step() !== 'Remove' || was === folder) continue
      const about = await drive.about(was)
      if (about && !about.trashed) await drive.trash(was) // first, so that nobody writes to it
      const todo = about ? await drive.list(`'${was}' in parents`) : []
      await Promise.all(Array.from({ length: 4 }, async () => { for (let f; (f = todo.pop());) await drive.remove(f.id) }))
    }
    for (const draft of drafts) if (draft !== folder) await drive.remove(draft)
    const now = entry()
    outlines.change(id, { old: now.old?.filter(f => !old.includes(f)), drafts: now.drafts?.filter(f => !drafts.includes(f)) })
  }

  /** Reads and writes what is new. */
  async function round() {
    for (let again = 5; ;) {
      try { return await once() } catch (e) { if (e.kind !== 'moved' || !--again) throw e }
      looked = 0
    }
  }
  async function once() {
    if (!token()) throw new DriveError('sign-in', 'The approval by Google has ended.')
    await flush()
    const about = await enter()
    const files = Date.now() - looked > DAY ? await look() : []
    await recheck()
    await pull()
    const up = await push()
    share({ state: 'saved', at: Date.now(), message: '', up, waiting: data.own > up })
    await finish(about)
    await tidy(files)
  }

  return { entry, token, drive, round, move, repair, locks, changeLocks, hideName, lookAgain() { looked = 0 } }
}

/** Keeps the outline of this tab and Google Drive in agreement. `changed()` is
    called when there is something new to show. */
export function makeSync(data, flush, changed, convert) {
  const id = outlines.mine, KEY = keyOf(id)
  let shared = statusOf(id)
  const share = more => {
    if (!outlines.find(id)) return
    shared = { ...statusOf(id), ...more }
    try { localStorage.setItem(KEY, JSON.stringify(shared)) } catch (e) { console.error(e) }
    changed()
  }
  const work = makeWork(id, data, flush, share, convert), { entry, token, drive } = work
  const on = () => !!entry().folder
  const others = 'BroadcastChannel' in globalThis ? new BroadcastChannel(KEY) : null
  let leader = false // one tab talks to Google
  let running = null, again = false, timer = 0

  /** Reads and writes everything that is new. */
  function sync() {
    clearTimeout(timer)
    timer = 0
    if (!on()) return Promise.resolve()
    if (!leader) { others?.postMessage('sync'); return Promise.resolve() }
    if (running) { again = true; return running }
    return run(work.round())
  }
  function run(what) {
    running = what.catch(e => {
      if (!e.kind) console.error(e)
      if (e.kind === 'missing' || e.kind === 'gone') work.lookAgain() // at the whole folder
      if (e.kind === 'sign-in') tokens.drop(entry().account)
      share({ state: ['offline', 'sign-in', 'gone', 'locked', 'readable', 'old'].includes(e.kind) ? e.kind : 'problem', message: e.message || String(e) })
    }).finally(() => {
      running = null
      if (again) { again = false; soon() }
    })
    return running
  }
  // This compares numbers, because another tab may note that all is saved at the
  // moment when something is stored here.
  const waits = () => shared.waiting || data.own > (shared.up ?? -1)
  /** Finds out if something waits from before the page was opened. */
  async function count() {
    if (!on()) return
    const { upTo, versions } = await data.unsent()
    if (versions.length) share({ waiting: true })
    else share({ up: Math.max(upTo, shared.up ?? 0), waiting: data.own > Math.max(upTo, shared.up ?? 0) })
  }
  const counted = count().catch(console.error)

  function soon() {
    if (!on() || !waits()) return
    if (!shared.waiting) share({ waiting: true })
    if (token() && !timer) timer = setTimeout(sync, SOON)
  }

  others?.addEventListener('message', () => { if (leader) sync() })
  let had = token()
  addEventListener('storage', e => {
    if (e.key === KEY) shared = statusOf(id)
    else if (e.key !== tokens.key) return e.key?.endsWith('.sync') ? changed() : undefined
    changed()
    if (leader && token() && !had) sync()
    had = token()
  })
  const poll = () => { if (on() && !document.hidden && token()) sync().then(() => catchUp(id)).then(changed).catch(console.error) }
  setInterval(() => {
    if (had && !token()) changed()
    had = token()
    poll()
  }, OFTEN)
  addEventListener('online', poll)
  document.addEventListener('visibilitychange', () => { if (document.hidden) { if (timer) sync() } else poll() })

  // The first time that this page read what is there, or could not.
  const started = new Promise(yes => {
    const begin = () => { leader = true; counted.then(sync).then(yes) }
    if (!on() || !token()) yes()
    if (!navigator.locks) return begin()
    navigator.locks.request(KEY, { ifAvailable: true }, lock => {
      if (lock) { begin(); return new Promise(() => {}) }
      yes()
      navigator.locks.request(KEY, () => { begin(); return new Promise(() => {}) })
    })
  })

  /** Does something with nothing else going on, and fails if it does. */
  async function alone(f) {
    if (!leader) throw new DriveError('other', 'This outline is open in another tab. Close that one first.')
    while (running) await running
    clearTimeout(timer)
    timer = 0
    const what = f()
    run(what).then(sync)
    await what
  }

  /** Gets a folder for this outline: the one that it had, one that is there
      already if nothing is written here, or a new one. */
  async function link(account) {
    const there = makeDrive(() => tokens.of(account)), folders = await there.folders()
    await flush()
    const e = entry(), f = outlines.choose(account, folders, e.was ?? '', await data.blank())
    if (f.make) {
      const folder = await there.newName(), make = await there.newName()
      outlines.change(id, { account, folder, make, main: f.main, name: f.main || e.name !== NAME ? e.name : 'Outline from this browser' })
    } else outlines.change(id, { account, folder: f.id, main: f.main, name: nameOf(f.name) })
    outlines.adopt(account, folders)
  }

  return {
    /** `on` tells whether the outline has a place on Google Drive. */
    get status() {
      const { state } = shared
      return { ...shared, on: on(), waiting: waits(), account: entry().account, state: on() && !token() && state !== 'gone' ? 'sign-in' : state }
    },
    /** Whether there is a recent copy on Google Drive. */
    get recent() { return on() && Date.now() - (shared.at ?? 0) < DAY },
    get folder() { const { folder, make } = entry(); return folder && !make ? `https://drive.google.com/drive/folders/${folder}` : null },
    started,
    soon,
    sync,
    /** Asks Google for access. Without a click, most browsers block the window. */
    async connect() {
      const e = entry(), account = await getAccess(e.account || e.hint)
      if (!e.folder) await link(account)
      else if (e.account && account !== e.account) throw new DriveError('account', `You chose ${account}, but this outline is saved in the Google Drive of ${e.account}.`)
      else if (!e.account) {
        // Older versions did not always know it.
        if (!await makeDrive(() => tokens.of(account)).about(e.folder)) throw new DriveError('account', `This outline is not in the Google Drive of ${account}.`)
        outlines.change(id, { account })
      }
      had = token()
      share({ state: 'busy', message: '', ...e.folder ? {} : { waiting: true } })
      work.lookAgain()
      await sync()
    },
    /** Whether the outline is encrypted here. */
    get sealed() { return !!data.vault },
    /** The locked copies of the key: those that are here, or those of a folder
        that this browser cannot read yet. */
    get about() { return data.vault?.about ?? null },
    locks: () => work.locks(),
    /** Encrypts the outline, or the reverse, see above. */
    move: vault => alone(() => work.move(vault)),
    changeLocks: f => alone(() => work.changeLocks(f)),
    hideName: on => alone(() => work.hideName(on)),
    /** Writes the outline again, after files on Google Drive got lost. */
    repair: () => alone(() => work.repair()),
    /** Saves an outline whose folder was deleted to a new one. */
    async saveAgain() {
      const folder = await drive.newName(), make = await drive.newName()
      outlines.change(id, { folder, make, main: false })
      share({ state: 'busy', message: '', waiting: true })
      await sync()
    },
  }
}

// ----- Outlines that no tab shows -----

/** What is stored here about the encryption of an outline that is not open, or
    null. */
export async function aboutOf(id) {
  const journal = makeJournal({ changes: () => [], quiet: async () => {}, seen: () => false, changed: () => {}, show: () => {} }, baseOf(id), { quiet: true })
  try { return await journal.locks() } finally { journal.close() }
}
/** Opens an outline without showing it, and calls `f(work, items)`, where
    `items()` gives what is in it. */
async function quietly(id, f) {
  let items = null
  const journal = makeJournal({
    changes: () => [], quiet: async () => {}, seen: () => false, changed: () => {}, show: now => { items = now },
  }, baseOf(id), { quiet: true })
  try {
    const about = await journal.locks()
    if (about) {
      const key = await keys.find(about.id)
      if (!key) throw new DriveError('locked', 'This outline is encrypted, and has to be opened first.')
      journal.use(makeVault(about, key))
    }
    items = (await journal.open(() => core.fresh().dtor_doc.dtor_items)).items
    const share = more => { if (outlines.find(id)) localStorage.setItem(keyOf(id), JSON.stringify({ ...statusOf(id), ...more })) }
    return await f(makeWork(id, journal.drive, async () => {}, share), () => items)
  } finally { journal.close() }
}
/** The same for talking to Google. A tab that has the outline open does that by
    itself, and then this does nothing. */
const inBackground = (id, f) => navigator.locks
  ? navigator.locks.request(keyOf(id), { ifAvailable: true }, lock => lock ? quietly(id, f) : undefined) : Promise.resolve()

/** What is in an outline, with what is new on Google Drive if there is an
    approval. Null if this browser never got it and cannot get it now, or if it is
    encrypted and was not opened. */
export async function readOutline(id) {
  if (tokens.of(outlines.find(id).account)) await inBackground(id, work => work.round()).catch(e => { if (!e.kind) throw e })
  const { folder, make } = outlines.find(id), state = await quietly(id, async (_, items) => core.fromItems(items())).catch(e => { if (e.kind !== 'locked') throw e; return null })
  if (!state) return null
  return folder && !make && !statusOf(id).at && core.isBlank(state) ? null : state
}

let catching = false
/** Sends what is waiting in the other outlines, such as changes from when there
    was no connection. */
async function catchUp(id) {
  if (catching) return
  catching = true
  try {
    for (const e of outlines.all) {
      if (e.id === id || !e.folder || !statusOf(e.id).waiting || !tokens.of(e.account)) continue
      await inBackground(e.id, work => work.round()).catch(x => { if (!x.kind) console.error(x) })
    }
  } finally { catching = false }
}

// ----- Accounts -----

/** Adds the outlines that are in an account, and gives their number. */
export async function findOutlines(account) {
  const folders = await makeDrive(() => tokens.of(account)).folders()
  outlines.adopt(account, folders)
  return folders.length
}

/** Adds a new outline to the list. Its folder is made when it is opened. */
export async function newOutline(name, account) {
  const drive = makeDrive(() => tokens.of(account)), folder = await drive.newName(), make = await drive.newName()
  outlines.add({ id: folder, name, account, folder, main: false, make })
  return folder
}

/** Puts the folder of an outline in the trash of Google Drive. */
export async function trashOutline(id) {
  const { account, folder, make } = outlines.find(id)
  if (make || !folder) return
  try { await makeDrive(() => tokens.of(account)).trash(folder) } catch (e) { if (e.kind !== 'missing') throw e }
}

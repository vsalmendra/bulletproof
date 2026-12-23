// Saves the log of changes to Google Drive, and takes over what other devices
// saved there.
//
// A folder has numbered files, which are never edited: `change 7.json`, and now
// and then `checkpoint 7.json` with everything up to change 7. Each file has
// the id of the file with the next change. Google accepts an id once, so only
// one device can write the next change. The others read it first, and then try
// the one after it. In case Google ever accepts an id from two devices at the
// same moment, each device reads the files again that it just wrote or read.
import * as log from './log.js'
import { DriveError, makeDrive, signIn } from './google.js'

const KEY = 'bulletproof.drive'
const FOLDER = 'application/vnd.google-apps.folder'
const FORMAT = 1
const SOON = 4000 // after a change, so that typing makes few files
const OFTEN = 30000 // between looks for the changes of others
const DAY = 86400000
const KEEP = 30 * DAY // how long files stay that a checkpoint has made unnecessary

const read = () => { try { return JSON.parse(localStorage.getItem(KEY)) ?? {} } catch { return {} } }

/** `data` is the part of the journal about Google Drive. `flush()` stores what
    is only on the page so far, and `changed()` is called when there is something
    new to show. */
export function makeSync(data, flush, changed) {
  // All tabs see this: `on`, `account`, `token`, `until`, `state`, `message`,
  // and `at`, the time when everything was saved.
  let shared = read()
  const share = more => {
    shared = { ...read(), ...more }
    try { localStorage.setItem(KEY, JSON.stringify(shared)) } catch (e) { console.error(e) }
    changed()
  }
  const token = () => shared.token && shared.until > Date.now() ? shared.token : null
  const drive = makeDrive(token)
  const others = 'BroadcastChannel' in globalThis ? new BroadcastChannel(KEY) : null
  let leader = false // one tab talks to Google
  let running = null, again = false, timer = 0
  let looked = 0 // when all files were listed

  const parse = f => {
    const m = /^(change|checkpoint) (\d+)\.json$/.exec(f.name)
    return m && { id: f.id, whole: m[1] === 'checkpoint', n: Number(m[2]), at: Date.parse(f.createdTime) }
  }
  function check(file) {
    if (file.format > FORMAT) throw new DriveError('other', 'A newer version of this page saved to Google Drive. Reload the page.')
    return file
  }

  async function findFolder() {
    const q = `mimeType='${FOLDER}' and trashed=false and appProperties has { key='bulletproof' and value='outline' }`
    // If two devices made one at the same time, both use the older one.
    const [folder] = await drive.list(q)
    if (folder) return { folder: folder.id, first: folder.appProperties.first }
    const id = await drive.newName(), first = await drive.newName()
    await drive.makeFolder({ id, name: 'Bulletproof', appProperties: { bulletproof: 'outline', first } })
    return { folder: id, first }
  }

  /** Lists the folder and takes over what is new. This is for the start, and
      once a day, because devices that were away for long need a checkpoint. */
  async function look() {
    const { folder, first } = await findFolder()
    let state = await data.state()
    if (state?.folder !== folder) {
      state = { on: true, folder, n: 0, next: first, up: null, checkpoint: 0, versions: 0 }
      await data.set(state)
    } else if (!state.on) await data.set(state = { ...state, on: true })

    const files = (await drive.list(`'${folder}' in parents and trashed=false`)).map(parse).filter(Boolean)
    const now = Math.max(0, ...files.map(f => f.at)) // the clock here may be wrong
    for (const f of files) f.age = now - f.at
    const want = log.toRead(files, state.n), twice = log.twice(files)
    if (want.top > state.n && want.enough) {
      const found = [], todo = [...want.files]
      await Promise.all(Array.from({ length: 10 }, async () => {
        for (let f; (f = todo.pop());) {
          const file = await drive.read(f.id)
          if (!file) throw new DriveError('missing', 'A file on Google Drive is missing.')
          found.push(check(file))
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
    const checkpoint = Math.max(0, ...files.filter(f => f.whole).map(f => f.n))
    await data.set({ ...await data.state(), checkpoint })
    looked = Date.now()
    return files
  }

  /** Reads the files of the last round again. If one has other content now, two
      devices wrote it at the same moment. Then this one goes on from what is
      there, and what it wrote itself is written once more. */
  async function recheck() {
    const { recheck = [] } = await data.state()
    for (const { id, key, up } of recheck) {
      const file = await drive.read(id)
      if (!file || file.key === key) continue
      check(file)
      if (up !== undefined) await data.sent({ up })
      await data.take([file.versions], { n: file.n, next: file.next })
      break // what came after it is read again
    }
    if (recheck.length) await data.sent({ recheck: [] })
  }

  /** Follows the files from one to the next. */
  async function pull() {
    for (;;) {
      const state = await data.state(), file = await drive.read(state.next)
      if (!file) return
      check(file)
      await data.take([file.versions], {
        n: file.n, next: file.next, versions: (state.versions ?? 0) + file.versions.length,
        recheck: [...state.recheck ?? [], ...file.key ? [{ id: state.next, key: file.key }] : []].slice(-20),
      })
    }
  }

  async function push() {
    for (;;) {
      const state = await data.state(), { upTo, versions } = await data.unsent()
      if (!versions.length) {
        if (state.up !== upTo) await data.sent({ up: upTo })
        return
      }
      const n = state.n + 1, next = await drive.newName(), key = await drive.newName()
      try {
        await drive.write({ id: state.next, name: `change ${n}.json`, parents: [state.folder] }, { format: FORMAT, n, next, key, versions })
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

  async function tidy(files) {
    const state = await data.state()
    if (log.checkpointDue(state.n - state.checkpoint, state.versions ?? 0, state.size ?? 0)) {
      const versions = await data.everything()
      await data.sent({ size: versions.length })
      if (log.checkpointDue(state.n - state.checkpoint, state.versions ?? 0, versions.length)) {
        await drive.write({ id: await drive.newName(), name: `checkpoint ${state.n}.json`, parents: [state.folder] }, { format: FORMAT, n: state.n, next: state.next, versions })
        await data.sent({ checkpoint: state.n, versions: 0 })
      }
    }
    // They go to the trash of Google Drive, which keeps them for another 30 days.
    for (const f of log.toRemove(files, KEEP, 200)) {
      await drive.trash(f.id)
      await new Promise(yes => setTimeout(yes, 400)) // Google asks for at most 3 a second
    }
  }

  async function round() {
    if (!token()) throw new DriveError('sign-in', 'The approval by Google has ended.')
    let files = []
    await flush()
    if (Date.now() - looked > DAY) files = await look()
    await recheck()
    await pull()
    await push()
    share({ state: 'saved', at: Date.now(), message: '' })
    await tidy(files)
  }

  /** Reads and writes everything that is new. */
  function sync() {
    clearTimeout(timer)
    timer = 0
    if (!shared.on) return Promise.resolve()
    if (!leader) { others?.postMessage('sync'); return Promise.resolve() }
    if (running) { again = true; return running }
    running = round().catch(e => {
      if (!e.kind) console.error(e)
      if (e.kind === 'missing') looked = 0 // look at the whole folder again
      if (e.kind === 'sign-in') share({ token: null, state: 'sign-in', message: e.message })
      else share({ state: e.kind === 'offline' ? 'offline' : 'problem', message: e.message || String(e) })
    }).finally(() => {
      running = null
      if (again) { again = false; soon() }
    })
    return running
  }
  function soon() {
    if (shared.on && token() && !timer) timer = setTimeout(sync, SOON)
  }

  others?.addEventListener('message', () => { if (leader) sync() })
  addEventListener('storage', e => {
    if (e.key !== KEY) return
    const had = token()
    shared = read()
    changed()
    if (leader && token() && !had) sync()
  })
  const poll = () => { if (shared.on && !document.hidden && token()) sync() }
  setInterval(() => {
    if (leader && shared.on && !token() && shared.state !== 'sign-in') share({ token: null, state: 'sign-in', message: '' })
    poll()
  }, OFTEN)
  addEventListener('online', poll)
  document.addEventListener('visibilitychange', () => { if (document.hidden) { if (timer) sync() } else poll() })

  // The first time that this page read what is there, or could not.
  const started = new Promise(yes => {
    const begin = () => { leader = true; sync().then(yes) }
    if (!shared.on || !token()) yes()
    if (!navigator.locks) return begin()
    navigator.locks.request(KEY, { ifAvailable: true }, lock => {
      if (lock) { begin(); return new Promise(() => {}) }
      yes()
      navigator.locks.request(KEY, () => { begin(); return new Promise(() => {}) })
    })
  })

  return {
    get status() { return shared },
    /** Whether there is a recent copy on Google Drive. */
    get recent() { return !!shared.on && Date.now() - (shared.at ?? 0) < DAY },
    get folder() { return data.state().then(s => s?.folder ? `https://drive.google.com/drive/folders/${s.folder}` : null) },
    started,
    soon,
    sync,
    /** Asks Google for access. This has to come from a click. */
    async connect() {
      const got = await signIn(shared.account)
      share({ on: true, ...got, state: 'busy', message: '' })
      looked = 0
      try { share({ account: await drive.account() }) } catch (e) { console.error(e) } // only a hint for the next time
      await sync()
    },
    async stop() {
      share({ on: false, token: null, state: '', message: '', account: '' })
      const state = await data.state()
      if (state) await data.sent({ on: false })
    },
  }
}

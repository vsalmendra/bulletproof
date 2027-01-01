// The outlines that this browser knows, the account and the folder on Google
// Drive of each, and which one this tab shows. What happens to the list when an
// account is connected is decided in the Dafny code.
import { _dafny, Outlines } from './generated.js'
import { toDafny, fromDafny } from './core.js'
import { tokens } from './google.js'

const LIST = 'bulletproof.outlines'
const OPEN = 'bulletproof.open'
const OLD = 'bulletproof.drive' // from when there was one outline
export const NAME = 'My outline'
const FOLDER = 'Bulletproof'

/** What the names of everything start with that this browser stores about an
    outline. The first one has the names from when there was only one. */
export const baseOf = id => id ? `bulletproof-${id}` : 'bulletproof'

export const folderName = name => name === NAME ? FOLDER : `${FOLDER} – ${name}`
/** What a folder is called if Google should not see the name of the outline. The
    letters are from its address, to tell several apart. */
export const neutralName = folder => `${FOLDER} – Encrypted ${folder.slice(-4)}`
/** The name of an outline, from the name of its folder. */
export const nameOf = folder => folder.replace(/^Bulletproof(\s+[-–]\s+|$)/, '').trim() || NAME

const json = (storage, key) => { try { return JSON.parse(storage.getItem(key)) } catch { return null } }
const read = () => json(localStorage, LIST)
const old = () => json(localStorage, OLD) ?? {}
const write = list => localStorage.setItem(LIST, JSON.stringify(list))
// A list that was not stored yet: the outline from before there was one.
const first = () => ({ id: '', name: NAME, account: '', folder: '', main: true, hint: old().account ?? '' })
const fresh = () => ({ ...first(), id: 'new-' + crypto.randomUUID(), hint: '' })

const list = () => read() ?? [first()]

/** The outline that this tab shows. A tab stays with it, and a new tab shows
    the one that was opened last. */
const mine = (() => {
  let all = read()
  if (all && !all.length) { all = [fresh()]; try { write(all) } catch (e) { console.error(e) } }
  all ??= [first()]
  const wanted = [json(sessionStorage, OPEN), json(localStorage, OPEN)]
  const id = wanted.find(id => all.some(e => e.id === id)) ?? all[0].id
  try { sessionStorage.setItem(OPEN, JSON.stringify(id)) } catch { /* it is found again */ }
  return id
})()

const D = Outlines.__default
const toEntries = list => _dafny.Seq.from(list.map(e => Outlines.Entry.create_Entry(toDafny(e.id), toDafny(e.account), toDafny(e.folder), e.main)))
const toFolders = list => _dafny.Seq.from(list.map(f => Outlines.Folder.create_Folder(toDafny(f.id), f.main)))

/** Those of the folders that no outline has left. */
const current = folders => {
  const left = [...folders.flatMap(f => f.was), ...list().flatMap(e => e.old ?? [])]
  return D.Current(toFolders(folders), _dafny.Seq.from(left.map(id => toDafny(id))))
}

export const outlines = {
  mine,
  get all() { return list() },
  find: id => list().find(e => e.id === id) ?? null,
  get current() { return this.find(mine) },

  /** The first time, the outline that was here goes into the list, with the
      folder that it has. `state` is what its log knows about Google Drive. */
  begin(state) {
    if (read()) return
    const { on, account = '', token, until, at } = old(), folder = state?.folder ?? ''
    if (on && token && account && !tokens.of(account)) tokens.keep(account, token, until)
    if (on && at) localStorage.setItem('bulletproof.sync', JSON.stringify({ at }))
    write([on && folder ? { ...first(), account, folder } : { ...first(), was: folder }])
  },

  change(id, more) { write(list().map(e => e.id === id ? { ...e, ...more } : e)) },
  key: LIST,
  /** The names of all databases. */
  names: () => list().map(e => baseOf(e.id)),
  /** Forgets all outlines. A page that is loaded then starts a new one. */
  empty() { write([]) },
  add(e) { write([...list(), e]) },
  remove(id) { write(list().filter(e => e.id !== id)) },
  /** Makes this the outline to show when the page is loaded. */
  open(id) {
    sessionStorage.setItem(OPEN, JSON.stringify(id))
    localStorage.setItem(OPEN, JSON.stringify(id))
  },

  /** Adds the outlines of an account that this browser does not know, and takes
      over new names. `folders` are those on Google Drive, the oldest first. */
  adopt(account, folders) {
    // Those that are in another folder now, because they were encrypted, come first.
    const before = list(), moves = folders.flatMap(f => f.was.map(from => Outlines.Move.create_Move(toDafny(from), toDafny(f.id))))
    const was = Array.from(D.Follow(toEntries(before), toDafny(account), _dafny.Seq.from(moves)), (e, i) => {
      const x = before[i], folder = fromDafny(e.dtor_folder)
      return x.folder === folder ? x : { ...x, folder, main: e.dtor_main, old: [...x.old ?? [], x.folder] }
    })
    const now = Array.from(D.Adopt(toEntries(was), toDafny(account), current(folders)))
    const byId = new Map(folders.map(f => [f.id, f]))
    const next = now.map((e, i) => {
      const x = was[i] ?? { id: fromDafny(e.dtor_id), account, folder: fromDafny(e.dtor_folder), main: e.dtor_main }
      const f = x.account === account && !x.renamed ? byId.get(x.folder) : null
      return f && !(x.name && f.name === neutralName(f.id)) ? { ...x, name: nameOf(f.name) } : x
    })
    if (JSON.stringify(next) !== JSON.stringify(before)) write(next)
  },
  /** The folder for an outline that has none, or `{ make, main }`. */
  choose(account, folders, before, blank) {
    const c = D.Choose(toEntries(list()), toDafny(account), current(folders), toDafny(before), blank)
    if (c.is_New) return { make: true, main: c.dtor_main }
    const id = fromDafny(c.dtor_folder.dtor_id)
    return folders.find(f => f.id === id)
  },
  older: (folders, folder) => fromDafny(D.Older(toFolders(folders), toDafny(folder))),
  mayWrite: (e, account, there) => D.MayWrite(toEntries([e])[0], toDafny(account), there),

  /** Calls `f` when another tab changes the list. */
  onChange(f) { addEventListener('storage', e => { if (e.key === LIST || e.key === null) f() }) },
}

/** Removes everything that this browser has of an outline. */
export async function forget(id) {
  const base = baseOf(id)
  outlines.remove(id)
  // The first one shares the beginning of its names with settings that stay.
  const parts = ['outline', 'moved', 'view', 'backup', 'timer', 'damaged', 'sync', 'drive']
  for (const key of Object.keys(localStorage)) {
    if (parts.some(p => key === `${base}.${p}`) || key.startsWith(`${base}.tail.`)) localStorage.removeItem(key)
  }
  sessionStorage.removeItem(`${base}.steps`)
  await new Promise(yes => {
    const r = indexedDB.deleteDatabase(base)
    r.onsuccess = r.onerror = yes
    r.onblocked = () => setTimeout(yes, 2000) // it goes when the other tab lets go of it
  })
}

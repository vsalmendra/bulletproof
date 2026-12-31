// Requests to Google: signing in, and files on Google Drive. There is no
// server, so the browser gets a token that lasts an hour. The next one needs a
// window of Google, which browsers only let a click open unless the user allows
// pop-ups for the site.
const CLIENT = '957839214024-14fho36l4gtafnf6vn4pcjk349uastkm.apps.googleusercontent.com'
const SCOPE = 'https://www.googleapis.com/auth/drive.file' // only files that this app made
const SIGN_IN = 'https://accounts.google.com/gsi/client'
const API = 'https://www.googleapis.com/drive/v3'
const UPLOAD = 'https://www.googleapis.com/upload/drive/v3/files'
const LARGE = 4000000 // bytes; Google takes up to 5 MB in one request

const FOLDER = 'application/vnd.google-apps.folder'
const TOKENS = 'bulletproof.tokens'

/** `kind`: 'sign-in', 'offline', 'full', 'taken', 'missing', 'gone' (the folder
    of the outline), 'account' (the wrong one), 'locked' (the key is missing),
    'readable' (the folder is, and the copy here is encrypted) or 'other'. */
export class DriveError extends Error {
  constructor(kind, message) { super(message); this.kind = kind }
}
const sleep = ms => new Promise(yes => setTimeout(yes, ms))

// What Google gave access to, by the address of the account. All tabs share it.
const kept = () => { try { return JSON.parse(localStorage.getItem(TOKENS)) ?? {} } catch { return {} } }
export const tokens = {
  key: TOKENS,
  of(account) { const t = account ? kept()[account] : null; return t && t.until > Date.now() ? t.token : null },
  keep(account, token, until) { localStorage.setItem(TOKENS, JSON.stringify({ ...kept(), [account]: { token, until } })) },
  drop(account) {
    const { [account]: had, ...rest } = kept()
    if (had) localStorage.setItem(TOKENS, JSON.stringify(rest))
  },
}

let script = null
/** Google's script is only loaded once the user has asked to connect. */
const loadScript = () => script ??= new Promise((yes, no) => {
  if (globalThis.google?.accounts?.oauth2) return yes()
  const s = document.createElement('script')
  s.src = SIGN_IN
  s.onload = yes
  s.onerror = () => { script = null; s.remove(); no(new DriveError('offline', 'Google cannot be reached.')) }
  document.head.append(s)
})

/** Opens Google's window. `hint` is the account from the last time, and without
    one the user chooses. */
async function signIn(hint) {
  await loadScript()
  return new Promise((yes, no) => {
    const failed = e => no(Object.assign(new DriveError('sign-in', {
      popup_failed_to_open: 'The browser blocked the window of Google.', popup_closed: 'The window of Google was closed.',
      access_denied: 'Google did not give access.',
    }[e] ?? `Google did not give access (${e}).`), { blocked: e === 'popup_failed_to_open' }))
    google.accounts.oauth2.initTokenClient({
      client_id: CLIENT, scope: SCOPE,
      callback: r => {
        if (r.error) return failed(r.error)
        if (!google.accounts.oauth2.hasGrantedAllScopes(r, SCOPE)) return failed('access_denied')
        yes({ token: r.access_token, until: Date.now() + (Number(r.expires_in) - 60) * 1000 })
      },
      error_callback: e => failed(e.type),
    }).requestAccessToken(hint ? { prompt: '', login_hint: hint } : { prompt: 'select_account' })
  })
}

/** Asks Google for access, and gives the address of the account that the user
    chose. Without a click, most browsers block the window. */
export async function getAccess(hint) {
  const { token, until } = await signIn(hint)
  const account = await makeDrive(() => token).account()
  if (!account) throw new DriveError('other', 'Google did not tell which account this is.')
  tokens.keep(account, token, until)
  return account
}

// Google allows 30 properties of 124 bytes, so each folder gets one of its own.
const WAS = 20
/** The folders that an outline was in, the last one first. */
export const wasIn = p => Array.from({ length: WAS }, (_, i) => p[`was${i}`]).filter(Boolean)
export const toWas = list => Object.fromEntries(list.slice(0, WAS).map((id, i) => [`was${i}`, id]))

/** Files on Google Drive. `token()` gives the token, or null if it has ended. */
export function makeDrive(token) {
  async function call(url, options = {}) {
    for (let wait = 1000; ; wait *= 2) {
      const t = token()
      if (!t) throw new DriveError('sign-in', 'The approval by Google has ended.')
      let r
      try {
        r = await fetch(url, { ...options, headers: { ...options.headers, Authorization: `Bearer ${t}` } })
      } catch { throw new DriveError('offline', 'Google Drive cannot be reached.') }
      if (r.ok) return r
      if (r.status === 401) throw new DriveError('sign-in', 'The approval by Google has ended.')
      if (r.status === 404) throw new DriveError('missing', 'A file on Google Drive is missing.')
      if (r.status === 409) throw new DriveError('taken', 'Another device was faster.')
      const error = (await r.json().catch(() => null))?.error, reason = error?.errors?.[0]?.reason ?? ''
      if (reason === 'storageQuotaExceeded') throw new DriveError('full', 'Your Google Drive is full.')
      if (reason === 'insufficientPermissions') throw new DriveError('sign-in', 'Google did not give access.')
      const again = r.status === 429 || r.status >= 500 || /rateLimit/i.test(reason)
      if (!again || wait > 16000) throw new DriveError('other', `Google Drive answered: ${error?.message ?? r.status}`)
      await sleep(wait * (1 + Math.random()))
    }
  }
  const json = async (url, options) => (await call(url, options)).json()
  const send = (method, body) => ({ method, headers: { 'Content-Type': 'application/json; charset=UTF-8' }, body: JSON.stringify(body) })
  let names = []

  return {
    /** The address of the account. */
    account: async () => (await json(`${API}/about?fields=user(emailAddress)`)).user?.emailAddress ?? '',
    /** A name for a file that does not exist yet. Google accepts it once. */
    async newName() {
      if (!names.length) names = (await json(`${API}/files/generateIds?count=100&space=drive&type=files`)).ids
      return names.pop()
    },
    async list(q) {
      const all = []
      let page = ''
      do {
        const params = new URLSearchParams({ q, pageSize: '1000', spaces: 'drive', orderBy: 'createdTime', fields: 'nextPageToken,files(id,name,createdTime,appProperties)' })
        if (page) params.set('pageToken', page)
        const r = await json(`${API}/files?${params}`)
        all.push(...r.files)
        page = r.nextPageToken
      } while (page)
      return all
    },
    /** The content of a file, or null if there is none. */
    async read(id) {
      try { return await json(`${API}/files/${encodeURIComponent(id)}?alt=media`) } catch (e) {
        if (e.kind === 'missing') return null
        throw e
      }
    },
    /** The folders of all outlines, the oldest first. Older versions of the page
        only know the one that is called 'outline', or do not know those that are
        'sealed'. `was` has the folders that an outline was in before. */
    async folders() {
      const has = value => `appProperties has { key='bulletproof' and value='${value}' }`
      return (await this.list(`mimeType='${FOLDER}' and trashed=false and (${has('outline')} or ${has('more')} or ${has('sealed')})`))
        .map(({ id, name, appProperties: p }) => ({ id, name, main: p.bulletproof === 'outline', was: wasIn(p) }))
    },
    /** The name and properties of a file, or null if there is none. */
    async about(id) {
      try { return await json(`${API}/files/${encodeURIComponent(id)}?fields=name,trashed,appProperties`) } catch (e) {
        if (e.kind === 'missing') return null
        throw e
      }
    },
    rename: (id, name) => call(`${API}/files/${encodeURIComponent(id)}?fields=id`, send('PATCH', { name })),
    /** Adds properties, or changes them. */
    mark: (id, appProperties) => call(`${API}/files/${encodeURIComponent(id)}?fields=id`, send('PATCH', { appProperties })),
    makeFolder: meta => json(`${API}/files?fields=id`, send('POST', { ...meta, mimeType: FOLDER })),
    /** Writes a new file. Fails with 'taken' if there is one with this id. */
    async write(meta, content) {
      const about = { ...meta, mimeType: 'application/json' }, data = new Blob([JSON.stringify(content)], { type: 'application/json' })
      if (data.size > LARGE) {
        const r = await call(`${UPLOAD}?uploadType=resumable&fields=id`, send('POST', about))
        await call(r.headers.get('Location'), { method: 'PUT', body: data })
        return
      }
      const edge = 'bulletproof' + Math.random().toString(36).slice(2)
      const body = new Blob([`--${edge}\r\nContent-Type: application/json; charset=UTF-8\r\n\r\n${JSON.stringify(about)}\r\n--${edge}\r\nContent-Type: application/json\r\n\r\n`, data, `\r\n--${edge}--`])
      await call(`${UPLOAD}?uploadType=multipart&fields=id`, { method: 'POST', headers: { 'Content-Type': `multipart/related; boundary=${edge}` }, body })
    },
    trash: id => call(`${API}/files/${encodeURIComponent(id)}?fields=id`, send('PATCH', { trashed: true })),
    /** Deletes a file for good. */
    async remove(id) {
      try { await call(`${API}/files/${encodeURIComponent(id)}`, { method: 'DELETE' }) } catch (e) { if (e.kind !== 'missing') throw e }
    },
  }
}

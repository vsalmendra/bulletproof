// Requests to Google: signing in, and files on Google Drive. There is no
// server, so the browser gets a token that lasts an hour, and only a click can
// get the next one.
const CLIENT = '957839214024-14fho36l4gtafnf6vn4pcjk349uastkm.apps.googleusercontent.com'
const SCOPE = 'https://www.googleapis.com/auth/drive.file' // only files that this app made
const SIGN_IN = 'https://accounts.google.com/gsi/client'
const API = 'https://www.googleapis.com/drive/v3'
const UPLOAD = 'https://www.googleapis.com/upload/drive/v3/files'
const LARGE = 4000000 // bytes; Google takes up to 5 MB in one request

/** `kind`: 'sign-in', 'offline', 'full', 'taken', 'missing' or 'other'. */
export class DriveError extends Error {
  constructor(kind, message) { super(message); this.kind = kind }
}
const sleep = ms => new Promise(yes => setTimeout(yes, ms))

let script = null
/** Google's script is only loaded when the user asks to connect. */
const loadScript = () => script ??= new Promise((yes, no) => {
  const s = document.createElement('script')
  s.src = SIGN_IN
  s.onload = yes
  s.onerror = () => { script = null; s.remove(); no(new DriveError('offline', 'Google cannot be reached.')) }
  document.head.append(s)
})

/** Opens Google's window. `hint` is the account from the last time. */
export async function signIn(hint) {
  await loadScript()
  return new Promise((yes, no) => {
    const failed = e => no(new DriveError('sign-in', {
      popup_failed_to_open: 'The browser blocked the window of Google.', popup_closed: 'The window of Google was closed.',
      access_denied: 'Google did not give access.',
    }[e] ?? `Google did not give access (${e}).`))
    google.accounts.oauth2.initTokenClient({
      client_id: CLIENT, scope: SCOPE,
      callback: r => {
        if (r.error) return failed(r.error)
        if (!google.accounts.oauth2.hasGrantedAllScopes(r, SCOPE)) return failed('access_denied')
        yes({ token: r.access_token, until: Date.now() + (Number(r.expires_in) - 60) * 1000 })
      },
      error_callback: e => failed(e.type),
    }).requestAccessToken(hint ? { prompt: '', login_hint: hint } : {})
  })
}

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
    makeFolder: meta => json(`${API}/files?fields=id`, send('POST', { ...meta, mimeType: 'application/vnd.google-apps.folder' })),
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
  }
}

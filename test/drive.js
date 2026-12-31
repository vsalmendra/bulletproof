// A Google Drive that only exists in the tests, for any number of devices and
// accounts. `window.chosen` is the account that the user picks in the window.
export function makeDrive() {
  const files = new Map() // id -> { id, name, mimeType, parents, appProperties, createdTime, trashed, content }
  const gone = f => f.trashed || !!files.get(f.parents?.[0])?.trashed
  const drive = {
    files, broken: null, reads: 0, clock: 0,
    get all() { return [...files.values()].filter(f => !gone(f) && f.content) },
    get folder() { return [...files.values()].find(f => f.mimeType.endsWith('folder')) },
    get folders() { return [...files.values()].filter(f => f.mimeType.endsWith('folder') && !f.trashed) },
    /** The files in a folder. */
    inside: name => drive.all.filter(f => files.get(f.parents[0]).name === name),
    byName: name => drive.all.find(f => f.name === name)?.content,
    /** Connects a device, which is a browser context. */
    async attach(context) {
      let token = 0
      // Browsers only let a click open a window.
      await context.addInitScript(() => addEventListener('click', e => { window.pressed = !!e.target.closest('button') }, true))
      await context.route('https://accounts.google.com/gsi/client', r => r.fulfill({
        contentType: 'text/javascript',
        body: `window.google = { accounts: { oauth2: {
          hasGrantedAllScopes: () => true,
          initTokenClient: c => ({ requestAccessToken: o => { window.asked = { ...c, ...o }; const click = window.pressed || localStorage.getItem('test.popups'); setTimeout(() => !click
            ? c.error_callback({ type: 'popup_failed_to_open' }) : window.refuse
            ? c.error_callback({ type: 'popup_closed' })
            : c.callback({ access_token: 'good ' + (window.chosen ?? o.login_hint ?? 'someone@example.com'), expires_in: 3599 }), 10) } }),
        } } }`,
      }))
      const uploads = new Map()
      await context.route('https://www.googleapis.com/**', async route => {
        const q = route.request(), url = new URL(q.url())
        const cors = { 'access-control-allow-origin': '*', 'access-control-expose-headers': 'Location', 'access-control-allow-headers': '*', 'access-control-allow-methods': '*' }
        const answer = (json, status = 200, headers = {}) => route.fulfill({ status, headers: { ...cors, ...headers }, contentType: 'application/json', body: JSON.stringify(json) })
        const fail = (status, reason = '') => answer({ error: { message: reason, errors: [{ reason }] } }, status)
        if (q.method() === 'OPTIONS') return answer({})
        const account = /^Bearer good (.+)$/.exec(q.headers().authorization ?? '')?.[1]
        if (!account) return fail(401)
        const has = id => files.has(id) && files.get(id).owner === account
        const make = (meta, content) => {
          if (files.has(meta.id)) return fail(409)
          if (meta.parents && !has(meta.parents[0])) return fail(404)
          files.set(meta.id, { createdTime: new Date(Date.UTC(2026, 0, 1) + drive.clock + files.size).toISOString(), ...meta, owner: account, content })
          return answer({ id: meta.id })
        }
        const act = async () => {
          const path = url.pathname
          if (path.endsWith('/about')) return answer({ user: { emailAddress: account } })
          if (path.endsWith('/generateIds')) return answer({ ids: Array.from({ length: 100 }, () => 'id' + Math.random().toString(36).slice(2)) })
          if (path.startsWith('/upload')) {
            const kind = url.searchParams.get('uploadType')
            if (kind === 'multipart') {
              const [, meta, content] = q.postData().split(/\r?\n?--bulletproof\w+(?:--)?/).map(p => p.slice(p.indexOf('\r\n\r\n') + 4))
              return make(JSON.parse(meta), JSON.parse(content))
            }
            if (q.method() === 'POST') {
              const key = String(++token)
              uploads.set(key, q.postDataJSON())
              return answer({}, 200, { Location: `https://www.googleapis.com/upload/drive/v3/files?uploadType=resumable&key=${key}` })
            }
            return make(uploads.get(url.searchParams.get('key')), q.postDataJSON())
          }
          const id = /\/files\/([^/]+)$/.exec(path)?.[1]
          if (id && !has(id)) { drive.reads++; return fail(404) }
          if (id && q.method() === 'PATCH') {
            const f = files.get(id), { appProperties, ...more } = q.postDataJSON()
            Object.assign(f, more, appProperties ? { appProperties: { ...f.appProperties, ...appProperties } } : {})
            return answer({ id })
          }
          if (id && q.method() === 'DELETE') {
            for (const f of [...files.values()]) if (f.id === id || f.parents?.[0] === id) files.delete(f.id)
            return route.fulfill({ status: 204, headers: cors })
          }
          if (id && !url.searchParams.has('alt')) {
            const { name, appProperties, ...f } = files.get(id)
            return answer({ name, appProperties, trashed: gone(f) })
          }
          if (id) { drive.reads++; return answer(files.get(id).content) }
          if (q.method() === 'POST') return make(q.postDataJSON())
          const query = url.searchParams.get('q'), parent = /^'(\w+)' in parents/.exec(query)?.[1]
          const kinds = Array.from(query.matchAll(/value='(\w+)'/g), m => m[1])
          return answer({ files: [...files.values()].filter(f => (!gone(f) || !query.includes('trashed=false')) && f.owner === account
            && (parent ? f.parents?.[0] === parent : f.mimeType.endsWith('folder') && kinds.includes(f.appProperties?.bulletproof)))
            .map(({ content, owner, ...f }) => f).sort((a, b) => a.createdTime < b.createdTime ? -1 : 1) })
        }
        if (drive.broken) {
          const r = await drive.broken(q, act, fail, route, context)
          if (r !== 'go on') return
        }
        return act()
      })
    },
  }
  return drive
}

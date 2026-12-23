// A Google Drive that only exists in the tests, for any number of devices.
export function makeDrive() {
  const files = new Map() // id -> { id, name, mimeType, parents, appProperties, createdTime, trashed, content }
  const drive = {
    files, broken: null, reads: 0, clock: 0,
    get all() { return [...files.values()].filter(f => !f.trashed && f.content) },
    get folder() { return [...files.values()].find(f => f.mimeType.endsWith('folder')) },
    byName: name => drive.all.find(f => f.name === name)?.content,
    /** Connects a device, which is a browser context. */
    async attach(context) {
      let token = 0
      await context.route('https://accounts.google.com/gsi/client', r => r.fulfill({
        contentType: 'text/javascript',
        body: `window.google = { accounts: { oauth2: {
          hasGrantedAllScopes: () => true,
          initTokenClient: c => ({ requestAccessToken: o => { window.asked = { ...c, ...o }; setTimeout(() => window.refuse
            ? c.error_callback({ type: 'popup_closed' }) : c.callback({ access_token: 'good', expires_in: 3599 }), 10) } }),
        } } }`,
      }))
      const uploads = new Map()
      await context.route('https://www.googleapis.com/**', async route => {
        const q = route.request(), url = new URL(q.url())
        const cors = { 'access-control-allow-origin': '*', 'access-control-expose-headers': 'Location', 'access-control-allow-headers': '*', 'access-control-allow-methods': '*' }
        const answer = (json, status = 200, headers = {}) => route.fulfill({ status, headers: { ...cors, ...headers }, contentType: 'application/json', body: JSON.stringify(json) })
        const fail = (status, reason = '') => answer({ error: { message: reason, errors: [{ reason }] } }, status)
        if (q.method() === 'OPTIONS') return answer({})
        if (q.headers().authorization !== 'Bearer good') return fail(401)
        const make = (meta, content) => {
          if (files.has(meta.id)) return fail(409)
          if (meta.parents && !files.has(meta.parents[0])) return fail(404)
          files.set(meta.id, { createdTime: new Date(Date.UTC(2026, 0, 1) + drive.clock + files.size).toISOString(), ...meta, content })
          return answer({ id: meta.id })
        }
        const act = async () => {
          const path = url.pathname
          if (path.endsWith('/about')) return answer({ user: { emailAddress: 'someone@example.com' } })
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
          if (id && q.method() === 'PATCH') { files.get(id).trashed = q.postDataJSON().trashed; return answer({ id }) }
          if (id) { drive.reads++; return files.has(id) ? answer(files.get(id).content) : fail(404) }
          if (q.method() === 'POST') return make(q.postDataJSON())
          const parent = /^'(\w+)' in parents/.exec(url.searchParams.get('q'))?.[1]
          return answer({ files: [...files.values()].filter(f => !f.trashed && (parent ? f.parents?.[0] === parent : f.mimeType.endsWith('folder')))
            .map(({ content, ...f }) => f).sort((a, b) => a.createdTime < b.createdTime ? -1 : 1) })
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

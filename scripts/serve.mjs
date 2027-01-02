// A small static server for trying out dist/ locally.
import { createServer } from 'node:http'
import { readFile } from 'node:fs/promises'
import { fileURLToPath } from 'node:url'
import path from 'node:path'

const dist = path.join(path.dirname(path.dirname(fileURLToPath(import.meta.url))), 'dist')
const types = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.svg': 'image/svg+xml', '.txt': 'text/plain', '.json': 'application/json',
  '.png': 'image/png', '.webmanifest': 'application/manifest+json' }
const port = Number(process.env.PORT ?? 8123)

createServer(async (req, res) => {
  const name = path.normalize(decodeURIComponent(new URL(req.url, 'http://x').pathname))
  const file = path.join(dist, name.endsWith('/') ? name + 'index.html' : name)
  try {
    if (!file.startsWith(dist + path.sep)) throw new Error('outside')
    const body = await readFile(file)
    res.writeHead(200, { 'content-type': (types[path.extname(file)] ?? 'application/octet-stream') + '; charset=utf-8', 'cache-control': 'no-store', 'access-control-allow-origin': '*' })
    res.end(body)
  } catch {
    res.writeHead(404).end('Not found')
  }
}).listen(port, '127.0.0.1', () => console.log(`http://localhost:${port}`))

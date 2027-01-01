// Checks that the site is what the public code gives.
//
//   git checkout v0.20.2 && npm ci && npm run build && node scripts/online.mjs
//
// It loads every file of the site, and compares it with dist/. The address of
// another copy of the site can be given. What the app shows as its version has to
// be the tag that is checked out. This trusts nothing that the site says about
// itself: files that are only in the list of the site are reported too.
import { createHash } from 'node:crypto'
import { readFileSync, readdirSync } from 'node:fs'
import { fileURLToPath, pathToFileURL } from 'node:url'
import path from 'node:path'

const hash = data => createHash('sha256').update(data).digest('hex')

/** What differs: `here` has the hashes of the files that were built, and
    `load(name)` gives a file of the site, or null. */
export async function compare(here, load) {
  const wrong = [], list = await load('version.json')
  if (!list) return ['The site cannot be reached.']
  let names = []
  try { const v = JSON.parse(list); names = [...Object.keys(v.files), ...Object.keys(v.later ?? {})] } catch { wrong.push('version.json cannot be read') }
  const todo = [...new Set([...Object.keys(here), ...names])].sort()
  await Promise.all(Array.from({ length: 8 }, async () => {
    for (let name; (name = todo.shift());) {
      const there = await load(name)
      if (!Object.hasOwn(here, name)) wrong.push(`${name} is only on the site`)
      else if (!there) wrong.push(`${name} is not on the site`)
      else if (hash(there) !== here[name]) wrong.push(`${name} is different`)
    }
  }))
  // The start page is also there without a name.
  const start = await load('')
  if (!start || hash(start) !== here['index.html']) wrong.push('The start page is not index.html')
  return wrong.sort()
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  const site = new URL(process.argv[2] ?? 'https://vsalmendra.github.io/bulletproof/'), dist = path.join(path.dirname(path.dirname(fileURLToPath(import.meta.url))), 'dist')
  const here = Object.fromEntries(readdirSync(dist).filter(f => !f.startsWith('.')).map(f => [f, hash(readFileSync(path.join(dist, f)))]))
  const wrong = await compare(here, async name => {
    const r = await fetch(new URL(name, site), { cache: 'no-store' })
    if (r.status === 404) return null
    if (!r.ok) throw new Error(`${name}: ${r.status}`)
    return Buffer.from(await r.arrayBuffer())
  })
  console.log(wrong.length ? `The site is not what this code gives:\n${wrong.map(w => `  ${w}`).join('\n')}` : `All ${Object.keys(here).length} files of ${site} are what this code gives.`)
  process.exitCode = wrong.length ? 1 : 0
}

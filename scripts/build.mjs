// Generates the JavaScript from the Dafny sources and assembles the site in
// dist/. Nothing generated is committed.
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { cpSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import path from 'node:path'
import { read } from './releases.mjs'

const root = path.dirname(path.dirname(fileURLToPath(import.meta.url)))
const at = (...p) => path.join(root, ...p)
const dafny = process.env.DAFNY ?? 'dafny'

rmSync(at('dist'), { recursive: true, force: true })
mkdirSync(at('build'), { recursive: true })
mkdirSync(at('dist'), { recursive: true })

// `npm run verify` checks the proofs; pass --verify to check them here too.
const verify = process.argv.includes('--verify') ? ['--verify-included-files'] : ['--no-verify']
execFileSync(dafny, ['translate', 'js', at('dafny/Timer.dfy'), at('dafny/History.dfy'), at('dafny/Sync.dfy'), at('dafny/Undo.dfy'), at('dafny/Outlines.dfy'), at('dafny/Vault.dfy'), at('dafny/Links.dfy'), at('dafny/Reminders.dfy'), at('dafny/Highlight.dfy'), at('dafny/Markdown.dfy'), at('dafny/Size.dfy'), '--include-runtime', ...verify, '--output', at('build/core')],
  { stdio: 'inherit' })

// The generated file is a script for Node. Make it a module for browsers too.
const generated = readFileSync(at('build/core.js'), 'utf8')
const header = "const BigNumber = require('bignumber.js');"
if (!generated.includes(header)) throw new Error('The output of Dafny has changed: no BigNumber import found')
writeFileSync(at('dist/generated.js'),
  "import BigNumber from './bignumber.js'\n" +
  generated.replace(header, '') +
  '\nexport { _dafny, BigNumber, Base, Text, Outline, Edits, Opml, Paste, App, Entries, Timer, Dates, Calendar, Format, Mirror, Versions, History, Sync, Undo, Outlines, Vault, Links, Reminders, Highlight, Board, Kinds, Markdown, Document, Size }\n')

cpSync(at('web'), at('dist'), { recursive: true })
cpSync(at('node_modules/bignumber.js/bignumber.mjs'), at('dist/bignumber.js'))
// Of the libraries for encryption, only the files that are used. They import each
// other, and get names that fit in one folder.
for (const [name, files] of [['ciphers', ['chacha', '_arx', '_poly1305', 'utils']], ['hashes', ['argon2', 'hkdf', 'hmac', 'sha2', 'blake2', '_blake', '_md', '_u64', 'utils']]]) {
  for (const f of files) {
    const text = readFileSync(at('node_modules/@noble', name, `${f}.js`), 'utf8').replace(/^(import .* from )'\.\/(\w+)\.js'/gm, (_, start, from) => {
      if (!files.includes(from)) throw new Error(`@noble/${name} needs ${from}.js, which is not in the site`)
      return `${start}'./noble-${name}-${from}.js'`
    })
    writeFileSync(at(`dist/noble-${name}-${f}.js`), text)
  }
}
cpSync(at('LICENSE'), at('dist/LICENSE.txt'))
// The library for diagrams is large. Browsers load it when there is a diagram.
const LATER = ['mermaid.js']
cpSync(at('node_modules/mermaid/dist/mermaid.min.js'), at('dist/mermaid.js'))
writeFileSync(at('dist/notices.txt'), [at('dist/notices.txt'), at('node_modules/mermaid/LICENSE'), at('node_modules/mermaid/THIRD_PARTY_NOTICES')].map((f, i) =>
  `${i === 1 ? '\n\nMermaid (mermaid.js)\n--------------------\n' : i ? '\n\nWhat Mermaid contains\n---------------------\n' : ''}${readFileSync(f, 'utf8')}`).join(''))

// The release notes are part of the code, so the version that the app shows is
// always the one that is running.
writeFileSync(at('dist/releases.js'), `export const releases = ${JSON.stringify(read(), null, 1)}\n`)

// Open pages compare their version with this file, and reload when it changes.
const hash = data => createHash('sha256').update(data).digest('hex')
const hashes = () => Object.fromEntries(readdirSync(at('dist')).filter(f => f !== 'version.json').sort().map(f => [f, hash(readFileSync(at('dist', f)))]))
const version = hash(JSON.stringify(hashes())).slice(0, 16)
const page = readFileSync(at('dist/index.html'), 'utf8')
const mark = '<meta name="version" content="">'
if (!page.includes(mark)) throw new Error('index.html has no place for the version')
writeFileSync(at('dist/index.html'), page.replace(mark, mark.replace('""', `"${version}"`)))
// The trial of the app in a sandbox is the same page, with other rules: no
// network at all, and something in memory instead of the storage.
const rules = /(<meta http-equiv="Content-Security-Policy" content=")[^"]*/, app = '<script type="module" src="app.js">'
if (!rules.test(page) || !page.includes(app)) throw new Error('index.html has changed, so the trial cannot be made from it')
writeFileSync(at('dist/trial-frame.html'), page.replace(rules, "$1default-src 'none'; script-src 'self'; style-src 'self'; img-src 'self' blob: data:; connect-src 'none'; base-uri 'none'; form-action 'none'")
  .replace('<link rel="manifest" href="manifest.webmanifest">\n', '').replace(app, `<script type="module" src="trial-frame.js"></script>\n${app}`))
const all = Object.entries(hashes()), part = later => Object.fromEntries(all.filter(([f]) => LATER.includes(f) === later))
writeFileSync(at('dist/version.json'), JSON.stringify({ version, files: part(false), later: part(true) }, null, 1))
writeFileSync(at('dist/.nojekyll'), '')
console.log('Built dist/')

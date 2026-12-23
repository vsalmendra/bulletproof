// Generates the JavaScript from the Dafny sources and assembles the site in
// dist/. Nothing generated is committed.
import { execFileSync } from 'node:child_process'
import { cpSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import path from 'node:path'

const root = path.dirname(path.dirname(fileURLToPath(import.meta.url)))
const at = (...p) => path.join(root, ...p)
const dafny = process.env.DAFNY ?? 'dafny'

rmSync(at('dist'), { recursive: true, force: true })
mkdirSync(at('build'), { recursive: true })
mkdirSync(at('dist'), { recursive: true })

// `npm run verify` checks the proofs; pass --verify to check them here too.
const verify = process.argv.includes('--verify') ? ['--verify-included-files'] : ['--no-verify']
execFileSync(dafny, ['translate', 'js', at('dafny/Timer.dfy'), '--include-runtime', ...verify, '--output', at('build/core')],
  { stdio: 'inherit' })

// The generated file is a script for Node. Make it a module for browsers too.
const generated = readFileSync(at('build/core.js'), 'utf8')
const header = "const BigNumber = require('bignumber.js');"
if (!generated.includes(header)) throw new Error('The output of Dafny has changed: no BigNumber import found')
writeFileSync(at('dist/generated.js'),
  "import BigNumber from './bignumber.js'\n" +
  generated.replace(header, '') +
  '\nexport { _dafny, BigNumber, Base, Text, Outline, Edits, Opml, Paste, App, Entries, Timer, Dates, Calendar, Format, Mirror }\n')

cpSync(at('web'), at('dist'), { recursive: true })
cpSync(at('node_modules/bignumber.js/bignumber.mjs'), at('dist/bignumber.js'))
cpSync(at('LICENSE'), at('dist/LICENSE.txt'))
writeFileSync(at('dist/.nojekyll'), '')
console.log('Built dist/')

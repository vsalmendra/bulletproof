// Fails if any Dafny code relies on something that is not proved, such as an
// assume statement, an axiom or an external function.
import { execFileSync } from 'node:child_process'
import { readdirSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import path from 'node:path'

const dir = path.join(path.dirname(path.dirname(fileURLToPath(import.meta.url))), 'dafny')
const files = readdirSync(dir).filter(f => f.endsWith('.dfy')).map(f => path.join(dir, f))
const out = execFileSync(process.env.DAFNY ?? 'dafny', ['audit', ...files], { encoding: 'utf8' })
process.stdout.write(out)
if (!out.includes('completed with 0 findings')) process.exit(1)

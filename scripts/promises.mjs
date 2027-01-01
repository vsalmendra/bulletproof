// What the app promises, and whether a change weakens it.
//
//   node scripts/promises.mjs list            every promise and what it means
//   node scripts/promises.mjs compare OLD NEW what differs between two commits and
//                                             needs the approval of a person
//
// A promise is a lemma or method in dafny/Promises.dfy. Its meaning is what it
// says, and every definition that it uses, apart from the code that it is about,
// which Promises.dfy names. New promises need no approval, and neither does
// new code or another proof.
//
// This only reads the files of a commit as text and runs nothing of it, because
// a check that a pull request could change would not be worth much.
import { execFileSync } from 'node:child_process'
import { readdirSync, readFileSync } from 'node:fs'
import { pathToFileURL } from 'node:url'

const START = /^  (?:\{:[^}]*\} )*(?:(?:ghost|opaque|twostate|least|greatest|static) )*(predicate|function|lemma|method|datatype|type|newtype|const)\s+(?:\{:[^}]*\} )*(\w+[?']*)/

// Without comments. Texts and the character " are skipped, because // can be in them.
const bare = s => s.replace(/'"'|"(?:[^"\\\n]|\\.)*"|\/\/.*$/gm, x => x[0] === '/' ? '' : x)
const flat = s => s.replace(/\s+/g, ' ').trim()

/** The modules of some files: what each imports, and its declarations. */
export function read(files) {
  const modules = {}
  for (const [file, text] of Object.entries(files)) {
    let m = null, d = null
    for (const line of bare(text).split('\n')) {
      const name = /^module\s+(?:\{:[^}]*\} )*(\w+)/.exec(line)?.[1]
      if (name) {
        if (modules[name]) throw new Error(`There are two modules ${name}`)
        m = modules[name] = { file, uses: {}, opened: [], all: {} }
        d = null
        continue
      }
      if (!m) { if (line.trim() && !(/^include "(\w+\.dfy)"$/.exec(line)?.[1] in files)) throw new Error(`${file}: not understood: ${line}`); continue }
      const use = /^  import (opened )?(\w+)(?: = (\w+))?(.*)$/.exec(line)
      if (use) {
        if (use[4].trim()) throw new Error(`${file}: not understood: ${line}`)
        m.uses[use[2]] = use[3] ?? use[2]
        if (use[1]) m.opened.push(use[3] ?? use[2])
        d = null
        continue
      }
      const s = START.exec(line)
      if (s) { d = { kind: s[1], name: s[2], lines: [] }; if (m.all[s[2]]) throw new Error(`${file}: two of ${s[2]}`); m.all[s[2]] = d }
      // Anything else that begins a declaration would be missed.
      else if (/^  \S/.test(line) && !/^  ([{}|]|by method)/.test(line)) throw new Error(`${file}: not understood: ${line}`)
      if (d) d.lines.push(line)
      else if (line.trim() && line !== '}') throw new Error(`${file}: not understood: ${line}`)
    }
  }
  return modules
}

/** What a lemma or method says, without how it is proved or done. */
function statement(d) {
  const end = d.lines.findIndex((l, i) => i > 0 && /^  \{/.test(l))
  if (end < 0) throw new Error(`The proof of ${d.name} does not begin on a line of its own`)
  return flat(d.lines.slice(0, end).join('\n'))
}

/** What a definition says. A faster way to compute the same, which Dafny
    checks against it, and notes for the proof are left out. */
function meaning(d) {
  const text = d.lines.join('\n'), i = text.search(/^ *\}? by method \{/m)
  return flat((i < 0 ? text : `${text.slice(0, i)}  }`).replace(/^\s*(assert|reveal|hide)\b[^;{}]*;$/gm, ''))
}

/** Every promise and every definition that it uses, each with its text. */
export function promises(files) {
  const modules = read(files), home = modules.Promises
  if (!home) return new Map()
  const code = new Set([...files['Promises.dfy'].matchAll(/^\/\/ Code: (.*)$/gm)].flatMap(x => x[1].trim().split(/\s+/)))
  const out = new Map([['The code that the promises are about', [...code].sort().join(' ')]])
  const visit = (module, text) => {
    const m = modules[module]
    for (const [, first, second] of text.replace(/'"'|"(?:[^"\\]|\\.)*"/g, '').matchAll(/(?<![\w.])(\w+[?']*)(?:\.(\w+[?']*))?/g)) {
      const places = first in m.uses ? [[m.uses[first], second]] : [module, ...m.opened].map(x => [x, first])
      for (const [x, name] of places) {
        const d = modules[x]?.all[name], full = `${x}.${name}`
        if (!d || code.has(full) || out.has(full)) continue
        if (d.kind === 'lemma' || d.kind === 'method') continue // only mentioned in a proof
        out.set(full, meaning(d))
        visit(x, out.get(full))
      }
    }
  }
  for (const d of Object.values(home.all)) {
    const text = d.kind === 'lemma' || d.kind === 'method' ? statement(d) : meaning(d)
    out.set(`Promises.${d.name}`, text)
    visit('Promises', text)
  }
  return out
}

// What keeps the promises from being changed unnoticed.
export const guards = ['.github/', 'scripts/promises.mjs', 'scripts/audit.mjs']

/** What was there and is gone or says something else. */
export function weakened(before, after) {
  return [...before].filter(([name, text]) => after.get(name) !== text).map(([name, text]) => ({ name, before: text, after: after.get(name) ?? null }))
}

const git = (...args) => execFileSync('git', args, { encoding: 'utf8', maxBuffer: 1 << 28 })
const filesAt = commit => Object.fromEntries(git('ls-tree', '--name-only', commit, 'dafny/').split('\n').filter(f => f.endsWith('.dfy'))
  .map(f => [f.slice('dafny/'.length), git('show', `${commit}:${f}`)]))
const commands = commit => JSON.stringify(JSON.parse(git('show', `${commit}:package.json`)).scripts)

/** What of the change between two commits needs approval, as lines of text. */
export function compare(before, after) {
  const out = git('diff', '--name-only', '--no-renames', before, after).split('\n').filter(f => guards.some(g => f.startsWith(g))).map(f => `${f} is part of this protection, and is changed.`)
  if (commands(before) !== commands(after)) out.push('The scripts of package.json are changed, and some of them check the proofs.')
  let next
  try { next = promises(filesAt(after)) } catch (e) { return [...out, `The promises cannot be read: ${e.message}`] }
  for (const w of weakened(promises(filesAt(before)), next)) out.push(w.after === null ? `${w.name} is gone. It was:\n    ${w.before}` : `${w.name} is changed.\n    Before: ${w.before}\n    After:  ${w.after}`)
  return out
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  const [what, before, after] = process.argv.slice(2)
  if (what === 'list') {
    const files = Object.fromEntries(readdirSync('dafny').filter(f => f.endsWith('.dfy')).map(f => [f, readFileSync(`dafny/${f}`, 'utf8')]))
    for (const [name, text] of promises(files)) console.log(`${name}\n    ${text}`)
  } else if (what === 'compare' && before && after) {
    const list = compare(before, after)
    console.log(list.length ? `This needs the approval of a person:\n\n${list.join('\n\n')}` : 'No promise is changed or gone.')
    process.exitCode = list.length ? 3 : 0
  } else { console.error('See the beginning of this file.'); process.exitCode = 1 }
}

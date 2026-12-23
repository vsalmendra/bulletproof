// Reads the release notes in CHANGELOG.md, which are also shown in the app.
//
//   node scripts/releases.mjs check HEAD^1   fails unless this commit is the release after that one
//   node scripts/releases.mjs notes          prints the notes of the newest release
//
// CONTRIBUTING.md has the rules.
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import path from 'node:path'

const NUMBER = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/
const isDay = s => /^\d{4}-\d\d-\d\d$/.test(s) && !isNaN(Date.parse(s)) && new Date(s).toISOString().startsWith(s)

/** The releases in a change log, newest first: { version, date, notes }. The
    app shows notes as plain text, so anything but headings and lines that
    start with "- " is refused, instead of looking wrong there. */
export function parse(text) {
  const releases = []
  // What comes before the first release is about the file itself.
  const start = text.search(/^## /m)
  for (const line of start < 0 ? [] : text.slice(start).split(/\r?\n/)) {
    if (!line.trim()) continue
    const heading = line.match(/^## (\S+) \((\S+)\)$/), note = line.match(/^- (\S.*)$/)
    if (heading) {
      const [, version, date] = heading
      if (!NUMBER.test(version) || !isDay(date)) throw new Error(`Not a version and a date: "${line}"`)
      releases.push({ version, date, notes: [] })
    } else if (note) {
      if (/`|\*\*|\]\(/.test(note[1])) throw new Error(`Notes are plain text, without Markdown: "${line}"`)
      releases.at(-1).notes.push(note[1])
    } else throw new Error(`Neither "## 1.2.3 (2026-12-31)" nor "- A note": "${line}"`)
  }
  if (!releases.length) throw new Error('There are no releases')
  for (const { version, notes } of releases) if (!notes.length) throw new Error(`${version} has no notes`)
  return releases
}

/** The versions that may come after this one: a fix, a feature, or a new major version. */
export function following(version) {
  const [major, minor, patch] = version.split('.').map(Number)
  return [`${major}.${minor}.${patch + 1}`, `${major}.${minor + 1}.0`, `${major + 1}.0.0`]
}

/** Why `releases` does not add exactly one release to those before, or null. */
export function problem(releases, before) {
  const [newest, ...rest] = releases.map(r => r.version), had = before.map(r => r.version)
  const next = following(had[0] ?? '0.0.0')
  if (newest === had[0]) return `Version ${newest} is already on main. Add a release to CHANGELOG.md: ${next.slice(0, 2).join(' or ')}.`
  if (rest.join() !== had.join()) return `CHANGELOG.md has to keep the releases on main and add one above them. On main: ${had.join(', ') || 'none'}. Here: ${[newest, ...rest].join(', ')}.`
  if (!next.includes(newest)) return `${newest} does not follow ${had[0] ?? 'the start'}. It can be ${next.join(', ')}.`
  if (before.length && releases[0].date < before[0].date) return `${newest} has an earlier date than ${had[0]}.`
  return null
}

const root = path.dirname(path.dirname(fileURLToPath(import.meta.url)))
const file = name => readFileSync(path.join(root, name), 'utf8')

/** The releases of this copy. Fails if package.json has another version. */
export function read() {
  const releases = parse(file('CHANGELOG.md')), { version } = releases[0]
  const lock = JSON.parse(file('package-lock.json'))
  for (const [name, has] of [['package.json', JSON.parse(file('package.json')).version], ['package-lock.json', lock.version], ['package-lock.json', lock.packages[''].version]]) {
    if (has !== version) throw new Error(`CHANGELOG.md begins with ${version}, but ${name} has ${has}. Run: npm version --no-git-tag-version --allow-same-version ${version}`)
  }
  return releases
}

function main([command, commit]) {
  const releases = read()
  if (command === 'notes') return console.log(releases[0].notes.map(n => `- ${n}`).join('\n'))
  if (command !== 'check' || !commit) throw new Error('Use: releases.mjs check <commit>, or releases.mjs notes')
  const git = (...args) => execFileSync('git', args, { cwd: root, encoding: 'utf8' })
  // The commit before the first release has no change log.
  const before = git('ls-tree', '--name-only', commit, 'CHANGELOG.md') ? parse(git('show', `${commit}:CHANGELOG.md`)) : []
  const wrong = problem(releases, before)
  if (wrong) throw new Error(wrong)
  console.log(`${releases[0].version} follows ${before[0]?.version ?? 'the start'}`)
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  try { main(process.argv.slice(2)) } catch (e) {
    console.error(process.env.GITHUB_ACTIONS ? `::error::${e.message}` : e.message)
    process.exit(1)
  }
}

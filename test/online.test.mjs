import test from 'node:test'
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { compare } from '../scripts/online.mjs'

const hash = s => createHash('sha256').update(s).digest('hex')
const site = (files, listed = Object.keys(files)) => {
  const all = { ...files, 'version.json': JSON.stringify({ files: Object.fromEntries(listed.map(f => [f, ''])) }) }
  return { all, here: Object.fromEntries(Object.entries(all).map(([f, s]) => [f, hash(s)])), load: more => async name => ({ ...all, '': files['index.html'], ...more })[name] ?? null }
}

test('the site is compared with what was built', async () => {
  const { here, load } = site({ 'index.html': 'page', 'app.js': 'code' })
  assert.deepEqual(await compare(here, load({})), [])
  assert.deepEqual(await compare(here, load({ 'app.js': 'other' })), ['app.js is different'])
  assert.deepEqual(await compare(here, load({ 'app.js': null })), ['app.js is not on the site'])
  assert.deepEqual(await compare(here, load({ '': 'other' })), ['The start page is not index.html'])
  assert.deepEqual(await compare(here, load({ 'version.json': '{"files":{"bad.js":""}}', 'bad.js': 'x' })), ['bad.js is only on the site', 'version.json is different'])
  assert.deepEqual(await compare(here, async () => null), ['The site cannot be reached.'])
})

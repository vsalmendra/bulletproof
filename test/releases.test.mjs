import test from 'node:test'
import assert from 'node:assert/strict'
import { following, parse, problem, read } from '../scripts/releases.mjs'

const log = (...versions) => versions.map(version => ({ version, date: '2026-12-23', notes: ['x'] }))

test('release notes are read', () => {
  assert.deepEqual(parse('# Notes\n\nAbout.\n\n## 0.2.0 (2026-12-31)\n\n- One.\n- Two.\n\n## 0.1.0 (2026-12-23)\n- First.\n'), [
    { version: '0.2.0', date: '2026-12-31', notes: ['One.', 'Two.'] },
    { version: '0.1.0', date: '2026-12-23', notes: ['First.'] },
  ])
  for (const wrong of ['', '# Notes', '## 0.1.0 (2026-12-23)', '## 0.1 (2026-12-23)\n- x', '## 0.1.0 (2026-02-30)\n- x', '## 0.1.0\n- x',
    '## 01.1.0 (2026-12-23)\n- x', '## 0.1.0 (2026-12-23)\nx', '## 0.1.0 (2026-12-23)\n- a `b`', '## 0.1.0 (2026-12-23)\n<<<<<<< HEAD\n- x']) {
    assert.throws(() => parse(wrong), undefined, wrong)
  }
})

test('a release follows the one before', () => {
  assert.deepEqual(following('0.9.3'), ['0.9.4', '0.10.0', '1.0.0'])
  assert.equal(problem(log('0.1.0'), []), null)
  for (const next of ['0.1.1', '0.2.0', '1.0.0']) assert.equal(problem(log(next, '0.1.0'), log('0.1.0')), null)
  assert.match(problem(log('0.1.0'), log('0.1.0')), /already on main/)
  assert.match(problem(log('0.3.0', '0.1.0'), log('0.1.0')), /does not follow/)
  // Another pull request was merged first, with the same number or another.
  assert.match(problem(log('0.2.0', '0.1.0'), log('0.2.0', '0.1.0')), /already on main/)
  assert.match(problem(log('0.2.0', '0.1.0'), log('0.1.1', '0.1.0')), /has to keep/)
  assert.match(problem(log('0.3.0', '0.2.0', '0.1.0'), log('0.1.0')), /has to keep/)
  assert.match(problem([{ version: '0.2.0', date: '2026-12-01' }, ...log('0.1.0')], log('0.1.0')), /earlier date/)
})

test('the version in package.json is the newest release', () => { read() })

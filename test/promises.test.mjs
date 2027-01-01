import test from 'node:test'
import assert from 'node:assert/strict'
import { readdirSync, readFileSync } from 'node:fs'
import { promises, weakened } from '../scripts/promises.mjs'

const files = Object.fromEntries(readdirSync('dafny').filter(f => f.endsWith('.dfy')).map(f => [f, readFileSync(`dafny/${f}`, 'utf8')]))
const now = promises(files)
/** What needs approval after a change of one file. */
const after = (file, from, to) => {
  assert.ok(files[file].includes(from), from)
  return weakened(now, promises({ ...files, [file]: files[file].replace(from, to) })).map(w => w.name)
}

test('the promises and what they mean are found', () => {
  for (const name of ['Promises.StaysValid', 'Promises.BackupsLoseNothing', 'Outline.WF', 'Outline.CleanItem', 'Timer.Good', 'Sync.Complete', 'Vault.Safe']) assert.ok(now.has(name), name)
  assert.ok(!now.has('App.Step'))
  assert.deepEqual(weakened(now, now), [])
})

test('what weakens a promise needs approval', () => {
  assert.deepEqual(after('Promises.dfy', '    ensures App.Load(App.Save(a)).Some?\n', ''), ['Promises.BackupsLoseNothing'])
  assert.deepEqual(after('Promises.dfy', 'requires App.Good(a)\n', 'requires App.Good(a) && a.query == ""\n').length, 1)
  assert.deepEqual(after('Promises.dfy', 'lemma UndoGivesBack', 'lemma UndoGivesSomething'), ['Promises.UndoGivesBack'])
  assert.deepEqual(after('Promises.dfy', '// Code: ', '// Code: Outline.WF '), ['Outline.WF'])
  assert.deepEqual(after('Promises.dfy', '// Code: ', '// Code: Something.New '), [])
  // Also when the promise stays as it is and its words mean something else.
  assert.deepEqual(after('Outline.dfy', '(|s| > 0 ==> s[0].depth == 0) &&', ''), ['Outline.WF'])
  assert.deepEqual(after('Vault.dfy', 'd.closed == o.closed', 'true'), ['Vault.Fine'])
})

test('other changes do not', () => {
  assert.deepEqual(after('Promises.dfy', '{ App.UndoStep(a, c); }', '{ assert true; App.UndoStep(a, c); }'), [])
  assert.deepEqual(after('Promises.dfy', '  // ----- Saving -----', '  lemma More(n: nat)\n    ensures n >= 0\n  {}\n'), [])
  assert.deepEqual(after('App.dfy', 'if c.SetText? || c.SetNote? then Apply(a, c) else Settle(Apply(a, c))', 'Settle(Apply(a, c))'), [])
  assert.deepEqual(after('App.dfy', '    | Undo\n', '    | Undo\n    | Undo2\n'), [])
  assert.deepEqual(after('Outline.dfy', '// The first row is at the top level', '// The first row'), [])
  // A faster way to do the same, which Dafny checks.
  assert.deepEqual(after('Mirror.dfy', 'if HasRef(s[k]) { out := out + [k as nat]; }', 'if HasRef(s[k]) { out := out + [k as nat]; } else {}'), [])
})

test('what is not understood stops the check', () => {
  assert.throws(() => promises({ ...files, 'App.dfy': files['App.dfy'].replace('  function MaxUndo', '  strange function MaxUndo') }), /not understood/)
})

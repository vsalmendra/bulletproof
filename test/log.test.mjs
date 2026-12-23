// Runs the generated log of changes outside a browser. That merging does not
// depend on the order, and that reading gives what was saved, is proved. These
// check examples, and that changes are as small as they should be.
import test from 'node:test'
import assert from 'node:assert/strict'
import * as core from '../dist/core.js'
import * as log from '../dist/log.js'

const { command: cmd } = core
const itemsOf = s => s.dtor_doc.dtor_items
const paste = text => core.step(core.fresh(), cmd.paste(0, 0, 0, '', '', text))
const show = items => Array.from(items, x => '  '.repeat(x.dtor_depth.toNumber()) + core.fromDafny(x.dtor_text))
const opened = l => show(log.open(l).items)

/** A device with an outline that is in the log. */
function begin(text, tab = 1) {
  const s = paste(text), r = log.save(log.start(tab), itemsOf(s))
  return { s, l: r.log, id: name => itemsOf(s).find(x => core.fromDafny(x.dtor_text) === name).dtor_id.toNumber() }
}
/** Another device that reads the same log, and does something there. */
function change(l, tab, f) {
  const o = log.open(log.receive(log.start(tab), log.everything(l)))
  const s = core.fromItems(o.items)
  const id = name => itemsOf(s).find(x => core.fromDafny(x.dtor_text) === name).dtor_id.toNumber()
  return log.save(o.log, itemsOf(core.step(s, f(id))))
}
const text = 'a\n\tb\n\tc\n\t\td\ne'

test('what was saved can be read', () => {
  const { l, s } = begin(text)
  assert.deepEqual(opened(l), show(itemsOf(s)))
  assert.equal(log.save(l, itemsOf(s)).change.length, 0)
  const again = log.receive(log.start(2), log.read(JSON.parse(JSON.stringify(log.write(log.everything(l))))))
  assert.deepEqual(opened(again), show(itemsOf(s)))
})

test('changes are small', () => {
  const { l } = begin(text)
  const size = f => change(l, 2, f).change.length
  assert.equal(size(id => cmd.setText(id('b'), 'bb', 2, false)), 1)
  assert.equal(size(id => cmd.moveDown(id('b'), id('b'))), 1)
  assert.equal(size(id => cmd.moveTo(id('c'), id('c'), id('a'), 'Before')), 1) // with all that is in it
  assert.equal(size(id => cmd.toggleDone(id('e'), id('e'))), 1)
  assert.equal(size(id => cmd.delete(id('c'), id('c'))), 2)
})

test('changes on two devices are put together, in any order', () => {
  const { l } = begin(text)
  const x = change(l, 2, id => cmd.setText(id('b'), 'B', 1, false)).change
  const y = change(l, 3, id => cmd.moveTo(id('e'), id('e'), id('b'), 'Before')).change
  const one = log.receive(log.receive(l, x), y), two = log.receive(log.receive(l, y), x)
  assert.deepEqual(opened(one), ['a', '  e', '  B', '  c', '    d'])
  assert.deepEqual(log.write(log.everything(one)), log.write(log.everything(two)))
  assert.deepEqual(log.write(log.everything(log.receive(one, x))), log.write(log.everything(one)))
})

test('the change that is saved later wins', () => {
  const { l } = begin(text)
  const first = change(l, 9, id => cmd.setText(id('b'), 'first', 5, false)).change
  const mine = change(l, 2, id => cmd.setText(id('b'), 'later', 5, false)).change
  const r = log.yieldTo(l, first, mine)
  assert.deepEqual(opened(r.log), ['a', '  later', '  c', '    d', 'e'])
  assert.deepEqual(opened(log.receive(log.receive(l, r.change), first)), opened(r.log))
})

test('nothing gets lost when devices move and delete around each other', () => {
  const { l } = begin(text)
  // One deletes the item that the other one writes in.
  const gone = change(l, 2, id => cmd.delete(id('c'), id('c'))).change
  const inside = change(l, 3, id => cmd.setText(id('d'), 'kept', 4, false)).change
  const r = opened(log.receive(log.receive(l, gone), inside))
  assert.ok(r.some(t => t.trim() === 'kept'), r.join('|'))
  // Each puts one item into the other's.
  const { l: two } = begin('x\ny\nz')
  const into = (id, a, b) => cmd.moveTo(id(a), id(a), id(b), 'Inside')
  let p, q
  try { p = change(two, 2, id => into(id, 'x', 'y')).change; q = change(two, 3, id => into(id, 'y', 'x')).change } catch {
    // There is no such place, so they are indented after a move.
    p = change(two, 2, id => cmd.indent(id('y'), id('y'))).change
    const swapped = log.receive(two, change(two, 4, id => cmd.moveDown(id('x'), id('x'))).change)
    q = change(swapped, 3, id => cmd.indent(id('x'), id('x'))).change
  }
  const both = opened(log.receive(log.receive(two, p), q))
  assert.deepEqual(both.map(t => t.trim()).sort(), ['x', 'y', 'z'])
})

test('damaged versions are refused', () => {
  const plain = log.write(log.everything(begin(text).l))
  assert.ok(log.read(plain))
  const err = console.error
  console.error = () => {}
  try {
    for (const bad of [null, {}, [null], [{}], [{ ...plain[0], id: 'x' }], [{ ...plain[0], text: 5 }], [{ ...plain[0], n: 1.5 }], [{ ...plain[0], pos: '1' }], [...plain, plain[0]]]) {
      assert.equal(log.read(bad), null, JSON.stringify(bad))
    }
  } finally { console.error = err }
})

test('undo keeps what others changed, part by part', () => {
  const { l } = begin(text)
  // This device moves b and renames it. Another one adds a note to it.
  const o = log.open(log.receive(log.start(2), log.everything(l)))
  const s = core.fromItems(o.items)
  const b = itemsOf(s).find(x => core.fromDafny(x.dtor_text) === 'b').dtor_id.toNumber()
  const moved = log.save(o.log, itemsOf(core.step(core.step(s, cmd.moveDown(b, b)), cmd.setText(b, 'B', 1, false))))
  const step = log.readStep(JSON.parse(JSON.stringify(log.writeStep(log.stepOf(o.log, moved.change)))))
  const theirs = change(moved.log, 3, id => cmd.setNote(id('B'), 'note', 4, false)).change
  const now = log.receive(moved.log, theirs)
  assert.deepEqual(opened(now), ['a', '  c', '    d', '  B', 'e'])
  const back = log.receive(now, log.takeBack(now, step, false))
  assert.deepEqual(opened(back), ['a', '  b', '  c', '    d', 'e'])
  assert.equal(core.fromDafny(log.open(back).items[1].dtor_note), 'note')
  const again = log.receive(back, log.takeBack(back, step, true))
  assert.deepEqual(opened(again), ['a', '  c', '    d', '  B', 'e'])
  // What was changed again by someone else has nothing to go back to.
  const later = log.receive(moved.log, change(moved.log, 3, id => cmd.setText(id('B'), 'theirs', 6, false)).change)
  assert.deepEqual(opened(log.receive(later, log.takeBack(later, step, false))), ['a', '  theirs', '  c', '    d', 'e'])
  assert.equal(log.readStep([[{ id: [1, 1] }]]), null)
})

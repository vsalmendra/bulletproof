import test from 'node:test'
import assert from 'node:assert/strict'
import * as core from '../dist/core.js'
import { command as cmd, timing } from '../dist/core.js'
import { Mirror, App, Timer } from '../dist/generated.js'

const MIN = 60000
const paste = (plain, s = core.fresh()) => core.step(s, cmd.paste(core.view(s).rows[0].id, 0, 0, '', '', plain))
const rows = s => core.view(s).rows
const show = s => rows(s).map(r => '  '.repeat(r.level) + (r.mirror ? '~' : '') + core.fromDafny(r.text) + (r.done ? ' x' : ''))
const all = s => [...s.dtor_doc.dtor_items]
const id = (s, text, n = 0) => rows(s).filter(r => core.fromDafny(r.text) === text)[n].id
/** Copies one item as a mirror and pastes it after another. */
const mirror = (s, of, after) => {
  s = core.step(s, timing.giveRefs(of, of), 1000)
  return core.step(s, cmd.putMirror(of, after))
}
const base = () => {
  const s = paste('A\n  one\n  two\nB\n  three\nC')
  return mirror(s, id(s, 'A'), id(s, 'three'))
}

test('a mirror shows the item and what is under it', () => {
  const s = base()
  assert.deepEqual(show(s), ['A', '  one', '  two', 'B', '  three', '  ~A', '    one', '    two', 'C'])
  assert.equal(all(s).length, 7) // stored once
  const t = core.step(s, cmd.setCollapsed(id(s, 'A', 1), true))
  assert.deepEqual(show(t), ['A', '  one', '  two', 'B', '  three', '  ~A', 'C'])
})

test('edits in one place show in all', () => {
  let s = base()
  const m = id(s, 'A', 1), one = id(s, 'one', 1)
  s = core.step(s, cmd.setText(m, 'A!', 2, false))
  s = core.step(s, cmd.style(m, 0, 2, 'b'))
  s = core.step(s, cmd.setNote(m, 'note', 4, false))
  s = core.step(s, cmd.setText(one, 'uno', 3, false))
  s = core.step(s, cmd.toggleDone(id(s, 'two', 1), id(s, 'two', 1)))
  assert.deepEqual(show(s), ['A!', '  uno', '  two x', 'B', '  three', '  ~A!', '    uno', '    two x', 'C'])
  assert.deepEqual(rows(s).filter(r => core.fromDafny(r.note) === 'note').length, 2)
  assert.deepEqual(core.pieces(rows(s)[0].raw)[0].kinds, ['b'])
  s = core.step(s, cmd.toggleDone(m, m))
  assert.deepEqual(show(s).filter(r => r.includes('A!')), ['A! x', '  ~A! x'])
  s = core.step(core.step(s, cmd.undo()), cmd.setText(id(s, 'A!'), 'A', 1, false))
  assert.deepEqual(show(s).filter(r => r.includes('A')), ['A', '  ~A'])
})

test('working under a mirror', () => {
  let s = base()
  const one = id(s, 'one', 1)
  assert.equal(one, `${id(s, 'A', 1)}.${id(s, 'one')}`)
  s = core.step(s, cmd.enter(one, 3, 3))
  const c = core.getCursor(s)
  assert.match(c.id, /^\d+\.\d+$/) // the cursor stays under the mirror
  s = core.step(s, cmd.setText(c.id, 'new', 3, false))
  assert.deepEqual(show(s), ['A', '  one', '  new', '  two', 'B', '  three', '  ~A', '    one', '    new', '    two', 'C'])
  s = core.step(s, cmd.indent(c.id, c.id))
  assert.equal(show(s)[8], '      new')
  // It cannot leave the item by outdenting further, as on a page of its own.
  s = core.step(core.step(s, cmd.outdent(c.id, c.id)), cmd.outdent(c.id, c.id))
  assert.equal(show(s)[8], '    new')
  // When everything under the mirror is deleted, the cursor goes to the mirror.
  for (const t of ['one', 'new', 'two']) s = core.step(s, cmd.delete(id(s, t, 1), id(s, t, 1)))
  assert.deepEqual(show(s), ['A', 'B', '  three', '  ~A', 'C'])
  assert.equal(core.getCursor(s).id, id(s, 'A', 1))
})

test('putting items under a mirror', () => {
  let s = base()
  s = core.step(s, cmd.moveTo(id(s, 'C'), id(s, 'C'), id(s, 'A', 1), 'Inside'))
  assert.deepEqual(show(s), ['A', '  one', '  two', '  C', 'B', '  three', '  ~A', '    one', '    two', '    C'])
  s = paste('A\nB\nC')
  s = mirror(s, id(s, 'A'), id(s, 'B'))
  s = core.step(s, cmd.setCursor({ id: id(s, 'C'), field: 'text', pos: 0 }))
  s = core.step(s, cmd.indent(id(s, 'C'), id(s, 'C')))
  assert.deepEqual(show(s), ['A', '  C', 'B', '~A', '  C'])
  assert.equal(core.getCursor(s).id, id(s, 'C', 1))
  // The original cannot go under its own mirror.
  s = core.step(s, cmd.moveTo(id(s, 'A'), id(s, 'A'), id(s, 'A', 1), 'Inside'))
  assert.deepEqual(show(s).filter(r => r.trim() === 'A').length, 1)
})

test('a mirror inside its original does not go on forever', () => {
  let s = paste('A\n  one\nB\n  two')
  s = mirror(s, id(s, 'A'), id(s, 'one'))
  assert.deepEqual(show(s), ['A', '  one', '  ~A', 'B', '  two'])
  s = mirror(s, id(s, 'A'), id(s, 'two'))
  s = mirror(s, id(s, 'B'), id(s, 'one'))
  const list = show(s)
  assert.ok(list.length < 40, String(list.length))
  assert.ok(list.includes('  ~B'))
})

test('deleting', () => {
  // A mirror goes alone.
  let s = base()
  assert.deepEqual(show(core.step(s, cmd.delete(id(s, 'A', 1), id(s, 'A', 1)))), ['A', '  one', '  two', 'B', '  three', 'C'])
  // Without its original, a mirror takes its place.
  s = core.step(s, cmd.delete(id(s, 'A'), id(s, 'A')))
  assert.deepEqual(show(s), ['B', '  three', '  A', '    one', '    two', 'C'])
  s = core.step(s, cmd.undo())
  assert.deepEqual(show(s), show(base()))
  // An item that is mirrored is not joined with the one above it.
  assert.deepEqual(show(core.step(s, cmd.backspace(id(s, 'A', 1)))), show(s))
})

test('cutting an original leaves a mirror of it in the clipboard', () => {
  let s = base()
  const a = id(s, 'A'), clip = core.copy(s, a, a, true)
  s = core.step(s, cmd.delete(a, a))
  s = core.step(s, cmd.paste(id(s, 'C'), 1, 1, clip.own, clip.html, clip.plain))
  assert.deepEqual(show(s), ['B', '  three', '  A', '    one', '    two', 'C', '~A', '  one', '  two'])
})

test('mirrors through the clipboard, a backup and a search', () => {
  let s = base()
  const m = id(s, 'A', 1), clip = core.copyMirrors(s, m, m)
  assert.equal(clip.plain, '- A\n')
  assert.deepEqual(show(core.step(s, cmd.paste(id(s, 'C'), 1, 1, clip.own, '', ''))).slice(-3), ['~A', '  one', '  two'])
  const back = core.load(core.save(s))
  assert.deepEqual(show(back), show(s))
  assert.deepEqual(show(core.step(core.fresh(), cmd.replace(core.readBackup(core.save(s)).items))), show(s))
  assert.deepEqual(show(core.step(core.step(s, cmd.setCursor(null)), cmd.search('two'))), ['A', '  two'])
  assert.deepEqual(core.tags(core.step(s, cmd.setText(id(s, 'A'), '#t', 2, false))).map(t => t.count), [1])
  // A mirror from another outline is an ordinary item.
  assert.deepEqual(show(paste('x\ny')).length, 2)
  const other = paste('x\ny')
  assert.deepEqual(show(core.step(other, cmd.paste(id(other, 'x'), 1, 1, clip.own, '', ''))), ['x', 'A', 'y'])
  // Zooming into a mirror opens the original.
  s = core.step(s, cmd.zoomTo(m))
  assert.deepEqual([core.zoomOf(s), show(s)], [id(base(), 'A'), ['one', 'two']])
})

test('dates and time entries count once', () => {
  let s = paste('A 2026-12-15\nB')
  s = mirror(s, id(s, 'A 2026-12-15'), id(s, 'B'))
  assert.deepEqual([...core.found(s).values()].map(x => x.length), [1])
  const wall = 1797336000
  s = core.step(s, timing.track(id(s, 'B'), wall), 0)
  s = core.step(s, timing.pause(wall + 600), 600000)
  const before = core.report(s, 'Today', wall + 700)
  assert.equal(before[0].seconds, 600)
  const entry = all(s).find(x => core.fromDafny(x.dtor_text).endsWith(' B') && core.fromDafny(x.dtor_text).startsWith('2')).dtor_id.toNumber()
  s = core.step(core.step(s, timing.giveRefs(entry, entry), 5), cmd.mirrorTo(entry, entry, entry, 'Following'))
  assert.equal(all(s).filter(x => Mirror.__default.IsMirror(x)).length, 2)
  assert.deepEqual(core.report(s, 'Today', wall + 700), before)
})

test('a mirror in a timed list is one task, and its time is on the original', () => {
  const wall = 1797336000
  let s = paste('Home\n  Paint\n    walls\nWork\n  List\n    x')
  s = core.step(s, timing.toggleTimed(id(s, 'List')))
  s = mirror(s, id(s, 'Paint'), id(s, 'x'))
  s = core.step(s, cmd.moveUp(id(s, 'Paint', 1), id(s, 'Paint', 1)))
  // A second mirror of the same item in the list does not count.
  s = mirror(s, id(s, 'Paint'), id(s, 'x'))
  s = core.step(s, cmd.zoomTo(id(s, 'List')))
  assert.equal(core.panel(s, wall).leaves, 2)
  s = core.step(s, timing.track(core.zoomOf(s), wall), 0)
  s = core.step(core.step(s, timing.begin(wall), 0), timing.work(core.zoomOf(s)), 0)
  for (let t = 1; t <= 5; t++) s = core.step(s, timing.tock(5 * MIN, wall + t * 60), t * MIN)
  const paint = core.panel(s, wall + 300, 5 * MIN).task
  assert.equal(paint.name, 'Paint')
  assert.equal(core.panel(s, wall + 300, 5 * MIN).taskMs, 5 * MIN)
  assert.equal(core.taskRows(s, 5 * MIN)[0].ms, 5 * MIN)
  assert.equal(core.liveRows(s, 5 * MIN).at(-1).id, rows(s)[0].id)
  // Completing the mirror completes the original, in this session.
  s = core.step(s, cmd.toggleDone(rows(s)[0].id, rows(s)[0].id), 5 * MIN)
  const stored = all(s).filter(x => [...x.dtor_meta].some(p => core.fromDafny(p.dtor_key) === 'own-ms'))
  assert.deepEqual(stored.map(x => x.dtor_id.toNumber()), [paint.id])
  assert.equal(core.panel(s, wall + 300, 5 * MIN).task.name, 'x')
  assert.equal(core.panel(s, wall + 300, 5 * MIN).session.tasks, 1)
  assert.equal(core.panel(s, wall + 300, 5 * MIN).leaves, 1)
  s = core.step(s, cmd.zoomTo(null))
  assert.ok(show(s).includes('  Paint x'))
})

test('random commands keep mirrors and originals the same', () => {
  let seed = 11
  const random = n => { seed = (seed * 48271) % 2147483647; return seed % n }
  const text = '#a b'
  let mirrors = 0, inside = 0
  for (let round = 0; round < 12; round++) {
    let s = paste('A\n  one\n    deep\n  two\nB\n  three\nC\nD')
    for (let i = 0; i < 130; i++) {
      const list = rows(s)
      if (!list.length || list.length > 150) break
      const pick = () => list[random(list.length)].id
      const x = pick()
      const y = random(3) ? x : pick()
      const run = [
        () => cmd.setText(x, text.slice(random(4)), 0, !!random(2)), () => cmd.setNote(x, 'n' + random(9), 1, false),
        () => cmd.enter(x, random(3), 3), () => cmd.enter(x, 99, 99), () => cmd.backspace(x), () => cmd.deleteForward(x), () => cmd.indent(x, y), () => cmd.outdent(x, y),
        () => cmd.moveUp(x, y), () => cmd.moveDown(x, y), () => cmd.moveTo(x, y, pick(), ['Before', 'Following', 'Inside'][random(3)]),
        () => cmd.delete(x, x), () => cmd.duplicate(x, y), () => cmd.toggleDone(x, y), () => cmd.setCollapsed(x, !random(4)), () => cmd.undo(), () => cmd.redo(),
        () => cmd.style(x, 0, 2, 'b'), () => cmd.putMirror(pick(), x), () => cmd.putMirror(pick(), x), () => cmd.zoomTo(random(3) ? null : x), () => cmd.toggleHideDone(),
        () => { const c = core.copy(s, x, x, !random(2)); return c ? cmd.paste(x, 9, 9, c.own, '', '') : cmd.undo() },
      ][random(23)]
      s = core.step(s, timing.giveRefs(x, x), 1 + random(1e6))
      const c = run()
      if (c.c?.is_PutMirror) s = core.step(s, timing.giveRefs(c.c.dtor_of.toNumber(), c.c.dtor_of.toNumber()), 1 + random(1e6))
      s = core.step(s, c)
      const items = all(s), M = Mirror.__default
      items.forEach((m, k) => {
        assert.ok(k === 0 ? m.dtor_depth.isZero() : m.dtor_depth.lte(items[k - 1].dtor_depth.plus(1)))
        if (!M.IsMirror(m)) return
        mirrors++
        const t = M.TargetOf(s.dtor_doc.dtor_items, k)
        assert.ok(t.is_Some)
        const o = items[t.dtor_value.toNumber()]
        for (const f of ['text', 'note']) assert.equal(core.fromDafny(m[`dtor_${f}`]), core.fromDafny(o[`dtor_${f}`]))
        assert.equal(m.dtor_done, o.dtor_done)
        assert.ok(k + 1 === items.length || items[k + 1].dtor_depth.lte(m.dtor_depth), 'nothing is stored under a mirror')
      })
      assert.equal(new Set(items.map(m => m.dtor_id.toString())).size, items.length)
      const v = core.view(s), keys = v.rows.map(r => r.id), cur = v.cursor
      assert.equal(new Set(keys).size, keys.length)
      if (cur) for (const k of 'anchor' in cur ? [cur.anchor, cur.head] : [cur.id]) assert.ok(keys.includes(k) || k === v.title?.id, `${k} in ${keys}`)
      if (typeof (cur?.id ?? cur?.head) === 'string') inside++
    }
  }
  assert.ok(mirrors > 500 && inside > 30, `${mirrors} ${inside}`)
})

test('mirrors in a large outline', () => {
  let s = paste(Array.from({ length: 9000 }, (_, i) => (i % 10 ? '  ' : '') + 'item ' + i).join('\n'))
  const a = rows(s)[0].id
  s = mirror(s, a, rows(s)[8990].id)
  s = mirror(s, a, rows(s)[20].id)
  assert.equal(rows(s).length, 9020)
  const all = core.step(s, cmd.setCursor({ anchor: a, head: rows(s)[8990].id })), c = core.getCursor(all)
  const clip = core.copy(all, c.anchor, c.head, true)
  const t = core.step(all, cmd.delete(c.anchor, c.head))
  const i = show(t).indexOf('item 0') // one of the mirrors took its place
  assert.equal(show(t)[i + 1], '  item 1')
  assert.ok(clip.plain.length > 90000)
  assert.ok(rows(core.step(all, cmd.toggleDone(c.anchor, c.head))).filter(r => r.done).length > 890)
})

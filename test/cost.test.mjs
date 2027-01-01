// Counts the steps of every command, at two sizes of the outline. A copy of the
// generated code counts each call and each round of a loop, and not the time, so
// the result is the same on every machine.
import test from 'node:test'
import assert from 'node:assert/strict'
import { cpSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs'

mkdirSync('build/cost', { recursive: true })
for (const f of ['core.js', 'bignumber.js']) cpSync(`dist/${f}`, `build/cost/${f}`)
writeFileSync('build/cost/generated.js', readFileSync('dist/generated.js', 'utf8').replace(/^(?! *(switch|class)).*(\)|=>) \{$/gm, '$&globalThis.steps++;'))
const core = await import('../build/cost/core.js')

const { command: c, timing: t } = core
const WALL = 1_800_000_000

/** How many steps the generated code takes during `f`. */
function steps(f) {
  globalThis.steps = 0
  f()
  return globalThis.steps
}

/** What people do, on an outline with n items in lists of eight. */
function operations(n) {
  const depth = [0, 1, 2, 2, 3, 3, 3, 2]
  const text = Array.from({ length: n }, (_, i) => `${'  '.repeat(depth[i % 8])}- item ${i} word${i * 7 % 50}${i % 9 ? '' : ' #tag'}${i % 30 ? '' : ' 2027-01-04 10:00'}`).join('\n')
  const s = core.step(core.fresh(), c.paste(0, 0, 0, '', '', text))
  const rows = core.view(s).rows, id = rows[Math.floor(n / 2)].id, tops = rows.filter(r => r.level === 0)
  const first = tops[0].id, top = tops[Math.floor(tops.length / 2)].id, last = tops.at(-1).id
  const saved = core.save(s), edited = core.step(s, c.setText(id, 'new', 1, false)), named = core.step(s, t.giveRefs(id, id))
  const mirrored = core.step(named, c.mirrorTo(id, id, last, 'Inside')), timed = core.step(s, t.toggleTimed(top))
  const many = core.step(core.step(s, t.giveRefs(first, last)), c.mirrorTo(first, last, last, 'Following'))
  const running = [t.track(top, WALL), t.begin(WALL), t.work(top)].reduce((a, x) => core.step(a, x), timed)
  const on = (state, x) => () => core.step(state, x)
  return {
    'type a text': on(s, c.setText(id, 'hello', 5, false)), 'type a note': on(s, c.setNote(id, 'x', 1, false)), style: on(s, c.style(id, 0, 3, 'b')), 'style many': on(s, c.styleRun(first, last, 'b')),
    enter: on(s, c.enter(id, 2, 2)), backspace: on(s, c.backspace(id)), 'delete forward': on(s, c.deleteForward(id)), indent: on(s, c.indent(id, id)), outdent: on(s, c.outdent(id, id)),
    'move up': on(s, c.moveUp(id, id)), 'move down': on(s, c.moveDown(id, id)), 'move to': on(s, c.moveTo(id, id, last, 'Inside')), delete: on(s, c.delete(id, id)), 'delete all': on(s, c.delete(first, last)),
    duplicate: on(s, c.duplicate(id, id)), 'duplicate all': on(s, c.duplicate(first, last)), complete: on(s, c.toggleDone(id, id)), 'complete all': on(s, c.toggleDone(first, last)), fold: on(s, c.setCollapsed(top, true)),
    'turn into': on(s, c.setKind(id, id, 'todo')), 'turn all into': on(s, c.setKind(first, last, 'todo')), board: on(s, c.setBoard(top, true)), 'add last': on(s, c.addLast()), 'add in': on(s, c.addIn(top)),
    paste: on(s, c.paste(id, 0, 0, '', '', 'a\n b\nc')), 'paste all': on(core.fresh(), c.paste(0, 0, 0, '', '', text)), 'zoom in': on(s, c.zoomTo(id)), 'zoom out': on(s, c.zoomOut()), search: on(s, c.search('word7 -x')),
    'hide completed': on(s, c.toggleHideDone()), 'set the cursor': on(s, c.setCursor({ id, field: 'text', pos: 1 })), 'select more': on(s, c.extend(true)), undo: on(edited, c.undo()),
    draw: () => core.view(s), 'draw a search': () => core.view(core.step(s, c.search('item > word7'))), copy: () => core.copy(s, first, last), 'write a backup': () => core.save(s), 'read a backup': () => core.load(saved),
    'give references': on(s, t.giveRefs(first, last)), mirror: on(named, c.mirrorTo(id, id, last, 'Inside')), 'type in an original': on(mirrored, c.setText(id, 'x', 1, false)), 'draw a mirror': () => core.view(mirrored),
    'mirror all': on(core.step(s, t.giveRefs(first, last)), c.mirrorTo(first, last, last, 'Following')), 'type among many mirrors': on(many, c.setText(first, 'x', 1, false)), 'delete many originals': on(many, c.delete(first, last)),
    'timed list': on(s, t.toggleTimed(top)), 'single task': on(timed, t.toggleSingle(id)), 'no timer': on(timed, t.toggleUntimed(id)), track: on(s, t.track(top, WALL)), pause: on(running, t.pause(WALL + 9)), 'begin a session': on(s, t.begin(WALL)),
    'end a session': on(running, t.finish(WALL + 9)), 'start a task': on(timed, t.work(top)), 'stop a task': on(running, t.rest()), 'time passes': on(running, t.tock(60, WALL + 5)), 'reset times': on(running, t.resetTimes(top)),
    star: on(s, t.toggleStar(id)), 'star a search': on(s, t.toggleSearch('a')), 'open a day': on(s, t.openDay(20500)), 'time pane': () => core.panel(running, WALL + 9), 'times in rows': () => core.taskRows(running),
    report: () => core.report(running, 'AllTime', WALL + 99), tags: () => core.tags(s), calendar: () => core.found(s), reminders: () => core.due(s, WALL, WALL + 1000), 'linked from': () => core.backlinks(s, 'x'), stars: () => core.stars(s),
  }
}

// Takes the items times those that have a mirror elsewhere, see the README.
const KNOWN = ['delete many originals']

test('no command grows faster than the outline', t => {
  const [small, large] = [200, 800].map(n => Object.fromEntries(Object.entries(operations(n)).map(([name, f]) => [name, steps(f)])))
  const over = []
  for (const name in small) {
    const growth = large[name] / small[name]
    t.diagnostic(`${name}: ${small[name]} and ${large[name]} steps, ${growth.toFixed(2)} times as many`)
    // Four times the items, and a little more for numbers that get longer.
    if (!(growth < (KNOWN.includes(name) ? 16 : 4.4))) over.push(`${name} ${growth}`)
  }
  assert.deepEqual(over, [])
})

test('some things do not depend on the outline', () => {
  const few = s => [() => core.lockDue({ now: 9e5, used: 1, left: null, after: 6e4, leaving: false, timing: false }), () => core.backupDue(9, 1, 0, 7, true), () => core.getCursor(s), () => core.zoomOf(s), () => core.canUndo(s)].map(steps)
  const at = n => few(core.step(core.fresh(), c.paste(0, 0, 0, '', '', 'a\n'.repeat(n))))
  assert.deepEqual(at(10), at(1000))
})

// Runs the generated code outside a browser. The proofs cover what must hold
// for every input; these check examples of what other applications produce.
import test from 'node:test'
import assert from 'node:assert/strict'
import * as core from '../dist/core.js'

const { command: cmd } = core
const show = s => core.view(s).rows.map(r => '  '.repeat(r.level) + (r.done ? '[x] ' : '') + core.fromDafny(r.text) + (r.note.length ? ` (${core.fromDafny(r.note)})` : ''))
const paste = (plain, html = '', own = '') => core.step(core.fresh(), cmd.paste(0, 0, 0, own, html, plain))

test('indented text, with tabs, spaces and uneven indentation', () => {
  assert.deepEqual(show(paste('a\n\tb\n\t\tc\nd')), ['a', '  b', '    c', 'd'])
  assert.deepEqual(show(paste('a\r\n    b\r\n\r\n      c\r\n  d\r\ne\r\n')), ['a', '  b', '    c', '  d', 'e'])
  assert.deepEqual(show(paste('    a\n  b\n')), ['a', 'b'])
})

test('bullets, numbers and check boxes', () => {
  assert.deepEqual(show(paste('- a\n  * b\n  • c\n1. d\n   2) e\n- [ ] f\n- [x] g\n- [COMPLETE] h')),
    ['a', '  b', '  c', 'd', '  e', 'f', '[x] g', '[x] h'])
  assert.deepEqual(show(paste('-5 degrees\n2026. A year\n-')), ['-5 degrees', '2026. A year', ''])
})

test('one line goes into the text', () => {
  let s = core.step(core.fresh(), cmd.setText(0, 'ab', 2, false))
  s = core.step(s, cmd.paste(0, 1, 1, '', '<b>- X</b>', '- X\n'))
  assert.deepEqual(show(s), ['a- Xb'])
  assert.equal(core.getCursor(s).pos, 4)
})

test('HTML lists, nested in the item or beside it', () => {
  const plain = 'a\nb\nc'
  assert.deepEqual(show(paste(plain, '<ul><li>a<ul><li><b>b</b> &amp; co</li></ul></li><li>c</li></ul>')), ['a', '  b & co', 'c'])
  // Google Docs puts the inner list beside the item, and the text in a paragraph.
  assert.deepEqual(show(paste(plain, '<meta charset="utf-8"><b style="font-weight:normal;"><ul><li dir="ltr"><p><span>a</span></p></li><ul><li><p>b</p></li></ul><li><p>c</p></li></ul></b>')), ['a', '  b', 'c'])
  assert.deepEqual(show(paste(plain, '<style>li{a}</style><!-- x --><P>Intro</P>\n<OL>\n<LI>a\n  a2</LI>\n<LI>c</LI></OL>')), ['Intro', 'a a2', 'c'])
})

test('Microsoft Word lists', () => {
  const p = (level, text) => `<p class=MsoListParagraph style='mso-list:l0 level${level} lfo1'><![if !supportLists]><span>·<span>&nbsp; </span></span><![endif]>${text}<o:p></o:p></p>`
  assert.deepEqual(show(paste('· a\n· b\n· c', p(1, 'a') + p(2, 'b') + p(1, 'c'))), ['a', '  b', 'c'])
})

test('HTML without a list gives way to the plain text', () => {
  assert.deepEqual(show(paste('a\n  b', '<div>a</div><div>&nbsp; b</div>')), ['a', '  b'])
})

test('OPML from Workflowy, as text or as a file', () => {
  const opml = `<?xml version="1.0"?>
<opml version="2.0">
  <head><ownerEmail>x@example.com</ownerEmail></head>
  <body>
    <outline text="&lt;b&gt;Bold&lt;/b&gt; &amp;amp; more" _note="line 1&#10;line 2">
      <outline text="child" _complete="true" /></outline>
    <outline text='it&apos;s &#x219;' />
  </body>
</opml>`
  const want = ['Bold & more (line 1\nline 2)', '  [x] child', "it's ș"]
  assert.deepEqual(show(paste(opml)), want)
  const { items } = core.readBackup(opml)
  assert.deepEqual(show(core.step(core.fresh(), cmd.replace(items))), want)
})

test('damaged and foreign files are refused', () => {
  const full = core.save(paste('a\n b\nc'))
  assert.ok(core.readBackup(full).items)
  for (let n = 0; n < full.length; n += 7) assert.ok(core.readBackup(full.slice(0, n)).error, `cut at ${n}`)
  assert.ok(core.readBackup('hello').error)
  assert.ok(core.readBackup('').error)
  assert.equal(core.load('<opml'), null)
})

test('a copy can be pasted in each format', () => {
  let s = paste('- [x] a & <b>\n  - b "q"\n    - c\n  - d')
  s = core.step(s, cmd.setNote(core.view(s).rows[1].id, 'note 1\nnote 2', 0, false))
  const ids = core.view(s).rows.map(r => r.id)
  const c = core.copy(s, ids[0], ids[0])
  assert.deepEqual(show(paste('', '', c.own)), show(s))
  assert.equal(c.plain, '- [x] a & <b>\n  - b "q"\n    note 1\n    note 2\n    - c\n  - d\n')
  assert.deepEqual(show(paste(c.plain, c.html)), ['a & <b>', '  b "q" (note 1\nnote 2)', '    c', '  d'])
})

test('text that is hard to store survives saving', () => {
  const texts = ['<outline text="x">', '&amp;lt; &#10; ]]>', "'\"`", '😀 👩‍👩‍👧 é e\u0301', ' leading and trailing ', '\u200f\u05d0']
  let s = core.fresh()
  for (const t of texts) {
    s = core.step(s, cmd.addLast())
    s = core.step(s, cmd.setText(core.getCursor(s).id, t, 0, false))
  }
  assert.deepEqual(show(core.load(core.save(s))), texts)
  s = core.step(core.fresh(), cmd.setText(0, 'a\ud800b\nc\td', 0, false))
  assert.deepEqual(show(core.load(core.save(s))), ['a\ufffdb c d'])
})

test('search ignores case in many alphabets and shows the way to a match', () => {
  // The item with the cursor stays visible during a search, so take it away.
  const s = core.step(paste('Rugăciune\n\tȘTEFAN și Ion\n\tother\nНовости\nΑΒΓ'), cmd.setCursor(null))
  const find = q => show(core.step(s, cmd.search(q)))
  assert.deepEqual(find('ștefan'), ['Rugăciune', '  ȘTEFAN și Ion'])
  assert.deepEqual(find('ion ȘTE'), ['Rugăciune', '  ȘTEFAN și Ion'])
  assert.deepEqual(find('новости'), ['Новости'])
  assert.deepEqual(find('αβγ'), ['ΑΒΓ'])
  assert.deepEqual(find('zzz'), [])
})

test('links and tags', () => {
  assert.deepEqual(core.pieces(core.view(paste('See https://a.b/c?d=1. #tag, (@me) a#b http://')).rows[0].raw).map(p => (p.tag ? 'tag:' : p.href ? 'link:' : 'plain:') + p.text),
    ['plain:See ', 'link:https://a.b/c?d=1', 'plain:. ', 'tag:#tag', 'plain:, (', 'tag:@me', 'plain:) a#b http://'])
})

test('large and deep outlines', () => {
  const deep = Array.from({ length: 1000 }, (_, i) => ' '.repeat(i) + 'x').join('\n')
  const d = paste(deep)
  assert.equal(core.view(d).rows.at(-1).level, 999)
  assert.equal(core.save(core.load(core.save(d))), core.save(d))
  const big = paste('word '.repeat(60000) + '\nb')
  assert.equal(core.save(core.load(core.save(big))), core.save(big))
})

test('a backup is offered when it is due', () => {
  const day = 86400000, t = 1800000000000
  assert.equal(core.backupDue(t, t - 8 * day, 0, 7 * day, true), true)
  assert.equal(core.backupDue(t, t - 8 * day, 0, 7 * day, false), false)
  assert.equal(core.backupDue(t, t - 6 * day, 0, 7 * day, true), false)
  assert.equal(core.backupDue(t, t - 8 * day, t - day / 2, 7 * day, true), false)
  assert.equal(core.backupDue(t, t - 8 * day, 0, 0, true), false)
})

test('entries across midnight, typed by hand, and saved in a backup', () => {
  const day = 86400, noon = Date.UTC(2026, 11, 15, 12) / 1000
  let s = paste('Garden\nHouse')
  const id = core.view(s).rows[0].id
  s = core.step(s, core.timing.track(id, noon + day / 2 - 3600)) // 23:00
  s = core.step(s, core.timing.pause(noon + day / 2 + 1800)) // 00:30
  const now = noon + day
  assert.deepEqual(core.report(s, 'Yesterday', now), [{ name: 'Garden', seconds: 3600 }])
  assert.deepEqual(core.report(s, 'Today', now), [{ name: 'Garden', seconds: 1800 }])
  // Another entry is added by typing.
  s = core.step(s, cmd.zoomTo(core.marked(s, 'EntriesMark')))
  s = core.step(s, cmd.addLast())
  s = core.step(s, cmd.setText(core.getCursor(s).id, '2026-12-16 09:00 – 09:15 House', 0, false))
  // The project was renamed after its time was tracked.
  s = core.step(s, cmd.setText(id, 'Allotment', 0, false))
  const want = [{ name: 'Allotment', seconds: 5400 }, { name: 'House', seconds: 900 }]
  assert.deepEqual(core.report(s, 'ThisWeek', now), want)
  assert.deepEqual(core.report(s, 'LastMonth', now), [])
  s = core.step(core.fresh(), cmd.replace(core.readBackup(core.save(s)).items))
  assert.deepEqual(core.report(s, 'ThisMonth', now), want)
})

test('random commands for time tracking', () => {
  let seed = 7
  const rnd = n => { seed = (seed * 1103515245 + 12345) % 2147483648; return Math.floor(seed / 65536) % n }
  let started = 0, timed = 0, began = null, checked = 0
  let s = paste('A\n\tB\n\t\tc\n\t\td\n\t\t\te\n\t\t\tf\n\t\tg\nH\n\ti'), now = 1000
  const known = new Set()
  const wall = () => 1797336000 + Math.floor(now / 1000)
  for (let i = 0; i < 1200; i++) {
    now += rnd(20000)
    // The page notes that it is open more often than this.
    if (i % 5 === 0) s = core.step(s, core.timing.tock(300000, wall()), now)
    const T = core.timing, page = core.panel(s, wall(), now)
    const id = rnd(9) ? core.view(s).rows[rnd(core.view(s).rows.length)]?.id ?? 0 : rnd(core.count(s))
    const list = page.list?.id ?? id
    const all = [T.toggleTimed(id), T.toggleSingle(id), T.work(list, id), T.setLength(rnd(700)), T.track(id, wall()), T.begin(wall()),
      T.track(list, wall()), T.work(list), rnd(3) ? T.work(list) : T.rest(), T.interrupt(), T.uninterrupt(), T.tock(300000, wall()), T.tock(300000, wall()), T.here(), cmd.toggleDone(id, id), cmd.undo(), cmd.redo(),
      cmd.zoomTo(id), rnd(3) ? T.tock(300000, wall()) : cmd.zoomTo(null), cmd.duplicate(id, id), cmd.indent(id, id), cmd.enter(id, 1, 1),
      rnd(5) ? T.tock(300000, wall()) : T.pause(wall()), rnd(5) ? T.tock(300000, wall()) : T.finish(wall()), rnd(9) ? T.tock(300000, wall()) : cmd.delete(id, id)]
    // Most of the time there are a session and a task.
    const c = !rnd(4) ? all[rnd(all.length)] : !page.session ? T.begin(wall()) : page.timing ? all[rnd(all.length)]
      : page.canStart ? T.work(list) : page.list ? cmd.toggleDone(id, id) : [T.toggleTimed(id), cmd.zoomTo(id)][rnd(2)]
    const before = s, total = () => [...s.dtor_doc.dtor_items].reduce((n, x) => n + Number([...x.dtor_meta].filter(m => core.fromDafny(m.dtor_key) === 'own-ms').map(m => core.fromDafny(m.dtor_value))[0] ?? 0), 0)
    const had = total()
    s = core.step(s, c, now)
    const p = core.panel(s, wall(), now)
    if (p.session && !page.session) started++
    if (p.timing && !page.timing) timed++
    // Starting a timer starts no other, and stopping one stops those below it.
    const on = x => [!!x.tracking, !!x.session, !!x.timing]
    if (c.is_Track) assert.deepEqual(on(p).slice(1), on(page).slice(1))
    if (c.is_Begin) assert.deepEqual(on(p), [!!page.tracking, true, !!page.timing])
    if (c.is_Work) assert.deepEqual(on(p).slice(0, 2), on(page).slice(0, 2))
    if (c.is_Pause) assert.deepEqual(on(p), page.tracking ? [false, false, false] : on(page))
    if (c.is_Finish) assert.deepEqual(on(p), [!!page.tracking, false, !page.session && !!page.timing])
    if (c.is_Rest) assert.deepEqual(on(p), [!!page.tracking, !!page.session, false])
    if (c.is_ToggleDone && p.timing) assert.ok(p.task, 'time goes to a task that is open')
    // Without a task, no time is added to any.
    if (!page.timing && s !== before && c.is_Tock) assert.equal(total(), had)
    // Whatever happens in between, a session has the time since it began.
    if (p.session && p.session.id !== page.session?.id && !known.has(p.session.id)) { began = now; known.add(p.session.id) }
    if (p.session) { checked++; assert.equal(p.session.spent, now - began) }
    if (i % 25 === 0) {
      core.taskRows(s, now); core.sessions(s, now); core.report(s, 'AllTime', wall())
      const text = core.save(s)
      assert.equal(core.save(core.load(text)), text)
    }
  }
  assert.ok(started > 3 && timed > 3, `${started} sessions, ${timed} times on tasks`)
  assert.ok(checked > 200, `${checked} checks`)
})

test('dates in items', () => {
  const day = (y, m, d) => Date.UTC(y, m - 1, d) / 86400000
  const days = text => [...core.found(paste(text)).keys()]
  const want = [day(2026, 12, 15)]
  for (const text of ['Call on 2026-12-15', '2026-12-15T09:35', '(2026-12-15)', 'Dec 15, 2026', 'Tue, Dec 15, 2026 at 9:00', 'december 15th 2026',
    '15 December 2026', '15 dec. 2026', 'the 15th Dec, 2026']) assert.deepEqual(days(text), want, text)
  for (const text of ['2026-02-30', '12026-12-15', '2026-12-155', 'Decade 15, 2026', '15 2026', 'Dec 2026', 'Dec 15', 'v2026-12-15', '1 may be 2026']) assert.deepEqual(days(text), [], text)
  assert.deepEqual(days('from 2026-12-15 to 2027-01-02, not 2026-12-15'), [...want, day(2027, 1, 2)])
  assert.deepEqual(core.monthWith(day(2028, 2, 10)), { year: 2028, month: 2, first: day(2028, 2, 1), count: 29, weekday: 1 })
})

test('pages of days', () => {
  const T = core.timing
  let s = paste('a')
  for (const d of [20437, 20435, 20436, 20435]) s = core.step(s, T.openDay(d))
  assert.equal(core.openDay(s), 20435)
  assert.equal(core.dayPages(s).size, 0)
  s = core.step(s, cmd.setText(core.view(s).rows[0].id, 'note', 4, false))
  assert.deepEqual([...core.dayPages(s)], [20435])
  assert.equal(core.found(s).size, 0)
  s = core.step(s, cmd.zoomTo(core.view(s).crumbs[0].id))
  s = core.step(s, cmd.zoomTo(core.view(s).title.id))
  assert.deepEqual(core.view(s).rows.filter(r => r.level === 0).map(r => core.fromDafny(r.text)), ['2025-12-13', '2025-12-14', '2025-12-15'])
})

const looks = (s, i = 0) => core.pieces(core.view(s).rows[i].raw).map(p => p.kinds.length ? `${p.text}<${p.kinds.toSorted().join(',')}>` : p.text).join('|')

test('styles move along with the text', () => {
  let s = core.step(core.fresh(), cmd.setText(0, 'one two three', 13, false))
  s = core.step(s, cmd.style(0, 4, 7, 'b'))
  s = core.step(s, cmd.style(0, 6, 13, 'bg-yellow'))
  assert.equal(looks(s), 'one |tw<b>|o<b,bg-yellow>| three<bg-yellow>')
  const styled = s
  // Typing inside, before and at the end of a style, and deleting.
  assert.equal(looks(core.step(s, cmd.setText(0, 'one twwo three', 7, false))), 'one |tww<b>|o<b,bg-yellow>| three<bg-yellow>')
  assert.equal(looks(core.step(s, cmd.setText(0, 'one Xtwo three', 5, false))), 'one X|tw<b>|o<b,bg-yellow>| three<bg-yellow>')
  assert.equal(looks(core.step(s, cmd.setText(0, 'o three', 1, false))), 'o| three<bg-yellow>')
  assert.equal(looks(core.step(s, cmd.setText(0, 'one two three!', 14, false, ['bg-yellow', 'i']))), 'one |tw<b>|o<b,bg-yellow>| three<bg-yellow>|!<i>')
  // Splitting and joining.
  s = core.step(s, cmd.enter(0, 5, 5))
  assert.equal(looks(s), 'one |t<b>')
  assert.equal(looks(s, 1), 'w<b>|o<b,bg-yellow>| three<bg-yellow>')
  s = core.step(s, cmd.backspace(core.view(s).rows[1].id))
  assert.equal(looks(s), looks(styled))
  // Taking styles away: one, one group, all.
  assert.equal(looks(core.step(s, cmd.style(core.view(s).rows[0].id, 4, 7, 'b'))), 'one two| three<bg-yellow>'.replace('two|', 'tw|o<bg-yellow>|').replace('|o<bg-yellow>| three<bg-yellow>', '|o three<bg-yellow>'))
  assert.equal(looks(core.step(s, cmd.style(core.view(s).rows[0].id, 0, 13, 'bg-'))), 'one |two<b>| three')
  assert.equal(looks(core.step(s, cmd.style(core.view(s).rows[0].id, 0, 13, ''))), 'one two three')
  // A backup, and the clipboard.
  assert.equal(looks(core.load(core.save(styled))), looks(styled))
  const clip = core.copy(styled, 0, 0)
  assert.equal(looks(paste(clip.plain, '', clip.own)), looks(styled))
  assert.equal(looks(paste('x\ny', clip.html)), looks(styled))
  assert.equal(clip.plain, '- one two three\n')
  const part = core.copyText(styled, 0, 5, 8)
  assert.deepEqual([part.plain, looks(paste(part.plain, part.html))], ['wo ', 'w<b>|o<b,bg-yellow>'])
})

test('styles from other applications', () => {
  const html = t => looks(paste('x\ny', `<ul><li>${t}</li><li>y</li></ul>`))
  assert.equal(html('a <b>b  <i>c</i></b> d <strong> e</strong>'), 'a |b <b>|c<b,i>| d |e<b>')
  assert.equal(html('<a href="https://a.b/?x=1&amp;y=2">site</a> <a href="javascript:alert(1)">bad</a>'), 'site<a:https://a.b/?x=1&y=2>| bad')
  assert.equal(html('<b style="font-weight:normal"><span style="font-weight:700;font-style:italic">x</span> y</b>'), 'x<b,i>| y')
  assert.equal(html('<mark>x</mark><code>y</code>'), 'x<bg-yellow>|y<c>')
  const workflowy = '<?xml version="1.0"?><opml version="2.0"><body><outline text="a &lt;b&gt;bold&lt;/b&gt; &lt;span class=&quot;colored bc-sky&quot;&gt;sky&lt;/span&gt; 1 &amp;lt; 2" /></body></opml>'
  assert.equal(looks(paste(workflowy)), 'a |bold<b>| |sky<bg-blue>| 1 < 2')
  // Our own backups are read literally.
  const s = core.step(core.fresh(), cmd.setText(0, '<b>not bold</b>', 0, false))
  assert.equal(looks(core.load(core.save(s))), '<b>not bold</b>')
})

test('tags are found as a whole', () => {
  const s = core.step(paste('a #art\nb #article\nc #Art, @anna\nd art'), cmd.setCursor(null))
  const find = q => show(core.step(s, cmd.search(q)))
  assert.deepEqual(find('#art'), ['a #art', 'c #Art, @anna'])
  assert.deepEqual(find('art').length, 4)
  assert.deepEqual(core.tags(s).map(t => [t.name, t.count]), [['#art', 2], ['#article', 1], ['@anna', 1]])
  assert.deepEqual([core.tagStart('a #ar', 5), core.tagStart('a#ar', 4), core.tagStart('#', 1), core.tagStart('a ', 2)], [2, null, 0, null])
})

test('the time of a task by hand', () => {
  const { timing } = core, MIN = 60000, wall = 1797336000
  let now = 0
  let s = core.step(paste('List\n  a\n    b\n  c'), core.timing.toggleTimed(core.view(paste('List\n  a\n    b\n  c')).rows[0].id))
  const [list, a, b, c] = core.view(s).rows.map(r => r.id)
  s = core.step(s, cmd.zoomTo(list))
  const row = id => core.taskRows(s, now).find(r => r.id === id)
  assert.equal(core.panel(s, wall, now).minutes, 20)
  s = core.step(s, timing.setAllotted(c, 45), now)
  assert.deepEqual([core.panel(s, wall, now).minutes, row(c).estimate, row(b).estimate, row(a).leaf], [55, 45, 10, false])
  s = core.step(s, timing.track(list, wall), now)
  s = core.step(core.step(s, timing.begin(wall), now), timing.work(list), now)
  now = MIN
  assert.equal(row(b).ms, MIN)
  // Time that was counted but not written yet is replaced, and stays in the session.
  s = core.step(s, timing.setTime(b, 5 * MIN), now)
  assert.deepEqual([row(b).ms, row(a).ms, core.panel(s, wall, now).session.spent], [5 * MIN, 5 * MIN, MIN])
  now = 2 * MIN
  assert.equal(row(b).ms, 6 * MIN)
  // The total of an item includes the items under it.
  s = core.step(s, timing.setTime(a, 8 * MIN), now)
  assert.deepEqual([row(a).ms, row(b).ms], [8 * MIN, 6 * MIN])
  s = core.step(s, timing.setTime(a, MIN), now)
  assert.equal(row(a).ms, 6 * MIN)
  s = core.load(core.save(core.step(s, timing.setAllotted(b, 0), now)))
  assert.equal(core.panel(core.step(s, cmd.zoomTo(0)), wall).minutes, 55)
  assert.equal(core.taskHue(45 * MIN, 45), core.taskHue(10 * MIN))
})

test('what is being timed is kept in the outline', () => {
  const { timing } = core, MIN = 60000, GAP = 5 * MIN, began = 1.7e12
  const wall = now => 1797336000 + Math.floor((now - began) / 1000)
  let s = paste('List\n  a\n  b'), now = began
  const [list, a, b] = core.view(s).rows.map(r => r.id)
  const go = c => { s = core.step(s, c, now) }
  const row = id => core.taskRows(s, now).find(r => r.id === id)
  const spent = () => core.panel(s, wall(now), now).session?.spent
  go(timing.toggleTimed(list)); go(cmd.zoomTo(list)); go(timing.track(list, wall(now))); go(timing.begin(wall(now))); go(timing.work(list))

  // Nothing changes while time passes, except a note once a minute.
  let writes = 0, texts = new Set()
  for (let i = 0; i < 600; i++) {
    now += 1000
    const before = s
    go(timing.tock(GAP, wall(now)))
    if (s !== before) { writes++; texts.add(core.save(s).replace(/ _meta-own-(timing-)?seen="\d+"/g, '')) }
  }
  assert.deepEqual([writes, texts.size, spent(), row(a).ms], [10, 1, 10 * MIN, 10 * MIN])
  assert.equal(core.save(s).match(/own-(timing-)?seen/g).length, 3)

  // Everything is there after loading, as if nothing had happened.
  now += 30000
  s = core.step(core.load(core.save(s)), cmd.zoomTo(0), now)
  assert.deepEqual([spent(), core.taskRows(s, now)[0].ms], [10.5 * MIN, 10.5 * MIN])
  const ids = core.taskRows(s, now).map(r => r.id)

  // Undo takes back the edit and not the time.
  go(cmd.toggleDone(ids[0], ids[0]))
  now += MIN
  go(cmd.undo())
  assert.deepEqual([row(ids[0]).ms, row(ids[1]).ms, spent()], [10.5 * MIN, MIN, 11.5 * MIN])
  go(timing.tock(GAP, wall(now)))

  // Asleep for hours: the session and the time on the task end when the page was last open.
  const text = core.save(s), left = now
  now += 180 * MIN
  assert.equal(spent(), 11.5 * MIN)
  go(timing.tock(GAP, wall(now)))
  assert.equal(spent(), undefined)
  assert.ok(core.panel(s, wall(now), now).tracking)
  assert.equal(core.panel(s, wall(now), now).timing, null)
  assert.equal(row(ids[0]).ms, 10.5 * MIN)
  const [done] = core.sessions(s, now)
  assert.deepEqual([done.spent, done.end], [11.5 * MIN, wall(left)])
  assert.doesNotMatch(core.save(s), /own-(timing-)?since/)

  // The clock was set back: what was counted stays, and counting goes on.
  s = core.load(text)
  now = left - 60 * MIN
  go(timing.tock(GAP, wall(now)))
  now += MIN
  assert.equal(spent(), 12.5 * MIN)
})

/** The outline as version 0.4 stored it: a session had a list, and its time went to the tasks. */
const older = (text, list) => text.replace(/ _meta-own-timing(-\w+)?="\w+"/g, '')
  .replace(/( _meta-own-open="yes")(.*?) _meta-own-seen="\d+"/, `$1 _meta-own-list="${list}"$2`)

test('a session from an older version becomes a session and the time on a task', () => {
  const { timing } = core, MIN = 60000, now = 1.7e12, wall = 1797336000
  let s = paste('List\n  a\n  b')
  const [list, , b] = core.view(s).rows.map(r => r.id)
  for (const c of [timing.toggleTimed(list), cmd.zoomTo(list), timing.track(list, wall), timing.begin(wall), timing.work(list, b)]) s = core.step(s, c, now)
  const ref = core.save(s).match(/own-ref="(\d+)"[^>]*text="List"|text="List"[^>]*own-ref="(\d+)"/)
  const old = older(core.save(s), ref[1] ?? ref[2])
  assert.match(old, /own-list/)
  assert.doesNotMatch(old, /own-timing/)
  for (const [away, on] of [[30000, true], [3 * MIN, false]]) {
    const at = now + away
    s = core.step(core.load(old), timing.tock(MIN, wall + away / 1000), at)
    const p = core.panel(s, wall + away / 1000, at)
    assert.deepEqual([!!p.tracking, !!p.session, !!p.timing], [true, on, on])
    assert.doesNotMatch(core.save(s), /own-list/)
    if (on) {
      assert.deepEqual([p.session.spent, p.task.name, p.taskMs], [30000, 'b', 30000])
      const later = core.panel(s, wall + 60, now + MIN)
      assert.deepEqual([later.session.spent, later.taskMs], [MIN, MIN])
    } else assert.equal(core.sessions(s, at)[0].spent, 0)
  }
  // Even older ones kept the last seconds outside of the outline.
  s = core.takeOver(core.load(old.replace(/ _meta-own-(since|seen)="\d+"/g, '')), now + 3 * MIN, 20000)
  const at = now + 3 * MIN + 5000
  s = core.step(s, timing.tock(MIN, wall + 185), at)
  assert.deepEqual([core.panel(s, wall + 185, at).session.spent, core.panel(s, wall + 185, at).taskMs], [25000, 25000])
  // It is taken over once.
  assert.equal(core.save(core.takeOver(s, now, 1000)), core.save(s))
})

test('three timers that do not need each other', () => {
  const { timing } = core, MIN = 60000, wall = 1797336000
  let now = 0
  let s = paste('Garden\n  Spring\n    dig\n    water\nHouse\n  Paint\n    walls\n    doors')
  const id = name => core.view(core.step(s, cmd.zoomTo(null))).rows.find(r => core.fromDafny(r.text) === name).id
  const go = c => { s = core.step(s, c, now) }
  const panel = () => core.panel(s, wall + now / 1000, now)
  const on = () => { const p = panel(); return [!!p.tracking, !!p.session, !!p.timing] }
  const ms = name => core.taskRows(core.step(s, cmd.zoomTo(id(name === 'dig' || name === 'water' ? 'Spring' : 'Paint'))), now).find(r => r.id === id(name)).ms
  go(timing.toggleTimed(id('Spring'))); go(timing.toggleTimed(id('Paint')))
  // Only a task.
  go(timing.work(id('Spring')))
  assert.deepEqual(on(), [false, false, true])
  now += MIN
  assert.equal(panel().taskMs, MIN)
  // Completed without a session, so it belongs to none, also not to a later one.
  go(cmd.toggleDone(id('dig'), id('dig')))
  assert.equal(panel().task.name, 'water')
  go(timing.setLength(25))
  go(timing.begin(wall + 60))
  assert.deepEqual(on(), [false, true, true])
  assert.deepEqual([panel().session.planned, panel().session.tasks], [25 * MIN, 0])
  now += MIN
  // A task of another list, which counts for the session as well.
  go(timing.work(id('Paint'), id('doors')))
  now += MIN
  assert.deepEqual([ms('water'), ms('doors'), ms('walls'), panel().session.spent], [MIN, MIN, 0, 2 * MIN])
  go(cmd.toggleDone(id('doors'), id('doors')))
  go(cmd.toggleDone(id('water'), id('water')))
  assert.deepEqual([panel().session.tasks, panel().task.name], [2, 'walls'])
  // After the last task the time on tasks stops, and the session goes on.
  go(cmd.toggleDone(id('walls'), id('walls')))
  assert.deepEqual(on(), [false, true, false])
  go(cmd.toggleDone(id('walls'), id('walls')))
  // Tracking and changing the project leaves the others alone.
  go(timing.work(id('Paint')))
  go(timing.track(id('House'), wall + 180)); go(timing.track(id('Garden'), wall + 180))
  assert.deepEqual(on(), [true, true, true])
  go(timing.rest())
  assert.deepEqual(on(), [true, true, false])
  go(timing.work(id('Paint')))
  go(timing.finish(wall + 180))
  assert.deepEqual(on(), [true, false, false])
  assert.equal(core.sessions(s, now)[0].tasks, 2)
  go(timing.begin(wall + 180)); go(timing.work(id('Paint')))
  go(timing.pause(wall + 200))
  assert.deepEqual(on(), [false, false, false])
  // What is not a timed list any more has no time.
  go(timing.work(id('Paint'))); go(timing.toggleTimed(id('Paint')))
  assert.deepEqual(on(), [false, false, false])
})

test('the length of sessions is taken over from the lists', () => {
  const { timing } = core
  const s = paste('List\n  a')
  const list = core.view(s).rows[0].id
  const old = core.load(core.save(core.step(s, timing.toggleTimed(list))).replace('_meta-timed="yes"', '_meta-timed="yes" _meta-length="25"'))
  assert.equal(core.panel(old, 0, 0).length, 25)
  assert.equal(core.panel(core.step(old, timing.setLength(40)), 0, 0).length, 40)
  assert.equal(core.panel(s, 0, 0).length, 60)
})

test('the start of tracking can be changed', () => {
  const { timing } = core, noon = Date.UTC(2026, 11, 15, 12) / 1000, H = 3600
  let s = paste('Garden\nHouse\n  a')
  const [garden, house, a] = core.view(s).rows.map(r => r.id)
  const go = (c, wall) => { s = core.step(s, c, wall * 1000) }
  const start = wall => core.panel(s, wall, wall * 1000).tracking.start
  go(timing.startAt(noon - H, noon), noon)
  assert.equal(core.panel(s, noon).tracking, null)
  go(timing.track(garden, noon - 2 * H), noon - 2 * H)
  go(timing.pause(noon - H + 30), noon - H + 30)
  go(timing.track(house, noon), noon)
  // Free time before it, and the exact second where the other entry ended.
  assert.deepEqual(core.planStart(s, noon - H / 2, noon), { start: noon - H / 2, future: false, clash: null })
  assert.deepEqual(core.planStart(s, noon - H, noon), { start: noon - H + 30, future: false, clash: null })
  assert.deepEqual(core.planStart(s, noon - H - 60, noon).clash, { name: 'Garden', start: noon - 2 * H, end: noon - H + 30 })
  assert.equal(core.planStart(s, noon + 60, noon).future, true)
  go(timing.startAt(noon - H, noon), noon)
  assert.equal(start(noon), noon - H + 30)
  assert.deepEqual(core.report(s, 'Today', noon), [{ name: 'Garden', seconds: H + 30 }, { name: 'House', seconds: H - 30 }])
  // Yesterday, and never in the future.
  go(timing.startAt(noon - 13 * H, noon), noon)
  assert.deepEqual(core.report(s, 'Yesterday', noon), [{ name: 'House', seconds: H }])
  go(timing.startAt(noon + H, noon), noon)
  assert.equal(start(noon), noon)
  // A session does not mind, and its time stays the same.
  go(timing.begin(noon + 600), noon + 600)
  go(timing.startAt(noon + 660, noon + 900), noon + 900)
  assert.equal(start(noon + 900), noon + 660)
  go(timing.startAt(noon - 60, noon + 900), noon + 900)
  assert.equal(core.panel(s, noon + 900, (noon + 900) * 1000).session.spent, 300000)
  // What was changed is what is written at the end.
  go(timing.pause(noon + 900), noon + 900)
  assert.ok(core.save(s).includes('2026-12-15 11:59 – 12:15 House'))
})

test('search operators', () => {
  let s = paste('shop\n\tfresh milk\n\tmilk, not fresh\n\t\tbread\nbread\n\teat -it OR "not"\ngarden')
  const id = t => core.view(s).rows.find(r => core.fromDafny(r.text) === t).id
  s = core.step(s, cmd.setNote(id('garden'), 'water it', 0, false))
  s = core.step(s, cmd.toggleDone(id('fresh milk'), id('fresh milk')))
  s = core.step(s, cmd.setCursor(null))
  // The items that are found, without those that only lead to them.
  const find = q => core.view(core.step(s, cmd.search(q))).rows.map(r => core.fromDafny(r.text))
  assert.deepEqual(find('garden OR bread'), ['shop', 'milk, not fresh', 'bread', 'bread', 'garden'])
  assert.deepEqual(find('fresh milk'), ['shop', 'fresh milk', 'milk, not fresh'])
  assert.deepEqual(find('"fresh milk"'), ['shop', 'fresh milk'])
  assert.deepEqual(find('"fresh mi'), ['shop', 'fresh milk'])
  assert.deepEqual(find('milk -not'), ['shop', 'fresh milk'])
  assert.deepEqual(find('milk -"fresh milk"'), ['shop', 'milk, not fresh'])
  assert.deepEqual(find('fresh is:complete OR not'), ['shop', 'fresh milk', 'milk, not fresh'])
  assert.deepEqual(find('milk -is:complete'), ['shop', 'milk, not fresh'])
  assert.deepEqual(find('has:note'), ['garden'])
  assert.deepEqual(find('shop > bread'), ['shop', 'milk, not fresh', 'bread'])
  assert.deepEqual(find('shop > milk > bread'), ['shop', 'milk, not fresh', 'bread'])
  assert.deepEqual(find('milk > shop'), [])
  assert.deepEqual(find('bread >'), ['bread', 'eat -it OR "not"'])
  // What is not finished yet changes nothing.
  for (const q of ['garden -', 'garden OR', 'garden "']) assert.deepEqual(find(q), ['garden'])
  assert.equal(find('-').length, find('').length)
  // Completed items are found while they are hidden.
  s = core.step(s, cmd.toggleHideDone())
  assert.deepEqual(find('fresh'), ['shop', 'milk, not fresh'])
  assert.deepEqual(find('is:complete'), ['shop', 'fresh milk'])
})

test('Markdown, as others write it', () => {
  const md = s => core.markdown(s).map(p => `${p.depth ? `${p.depth} ` : ''}${p.kind}${p.n || ''}: ${core.pieces(p.item).map(x => x.kinds.length ? `<${x.kinds.join(' ')}>${x.text}</>` : x.text).join('')}${p.note && `|${p.note}`}`)
  assert.deepEqual(md('***both*** **a *b*** snake_case_name 2 * 3 * 4 \\*no\\* **open'),
    ['p: <i b>both</> <b>a </><i b>b</> snake_case_name 2 * 3 * 4 *no* **open'])
  assert.deepEqual(md('a **** b __ c'), ['p: a **** b __ c'])
  assert.deepEqual(md('Title\n===\ntext  \nnext\\\nlast\n\nSub\n---\n# A #\n#tag'), ['h1: Title', 'p: text', 'br: next', 'br: last', 'h2: Sub', 'h1: A', 'p: #tag'])
  assert.deepEqual(md('- a\n  more\n\n  own\n  - b\n* c\n- - -\n3) d'), ['li: a more', '1 p: own', '1 li: b', 'li: c', 'rule: ', 'ol3: d'])
  assert.deepEqual(md('> a\n> b\n>> c\n\n~~~ py x\n# no\n\n  two\n~~~\nz'), ['quote1: a b', 'quote2: c', 'code: py x|# no\n\n  two', 'p: z'])
  assert.deepEqual(md('``a ` b`` <https://x.org> ![pic](http://y.org/p.png "T") <br>'), ['p: <c>a ` b</> <a:https://x.org>https://x.org</> <a:http://y.org/p.png>pic</> <br>'])
  assert.deepEqual(core.markdown('a | b\n--|--\n1 \\| 2 | `c`\n\nend').map(p => p.kind), ['table', 'p'])
  assert.deepEqual(core.markdown('|a|b|\n|-|-|\n|1 \\| 2||')[0].table.map(l => l.map(c => core.fromDafny(c.dtor_text))), [['a', 'b'], ['1 | 2', '']])
  for (const s of ['*a ', '[', '`a', '- x\n']) md(s.repeat(1000))
})

test('very long texts', () => {
  const long = 'word #tag '.repeat(3000).trim(), html = '<b>bold</b> and <i>not</i> '.repeat(100)
  for (const [plain, h] of [[long, ''], ['x'.repeat(50000), ''], [html.replace(/<.*?>/g, '').trim(), html]]) {
    let s = paste(plain, h)
    const raw = core.view(s).rows[0].raw
    assert.equal(core.pieces(raw).map(p => p.text).join(''), plain)
    s = core.load(core.save(s))
    assert.equal(core.fromDafny(core.view(s).rows[0].text), plain)
    s = core.step(s, cmd.setText(1, plain + '!', 1, false))
    assert.equal(core.copy(s, core.view(s).rows[0].id, core.view(s).rows[0].id).plain.length, plain.length + 3)
  }
})

test('the size of the text', () => {
  const up = []
  for (let n = 75; up.at(-1) !== n; n = core.otherTextSize(n, true)) up.push(n)
  assert.deepEqual(up, [75, 85, 100, 115, 130, 150, 175, 200])
  assert.deepEqual(up.map(n => core.otherTextSize(n, false)), [75, 75, 85, 100, 115, 130, 150, 175])
  assert.deepEqual([150, 75, 0, -3, 1e9, 99.6, 120].map(core.textSize), [150, 75, 100, 100, 100, 100, 100])
})

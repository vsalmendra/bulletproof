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
  assert.deepEqual(core.segments(core.toDafny('See https://a.b/c?d=1. #tag, (@me) a#b http://')).map(s => s.kind + ':' + s.text),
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

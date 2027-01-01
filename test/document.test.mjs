// Markdown documents to items and back.
import test from 'node:test'
import assert from 'node:assert/strict'
import * as core from '../dist/core.js'

const { command: cmd } = core
const text = core.fromDafny
const paste = (plain, html = '') => core.step(core.fresh(), cmd.paste(0, 0, 0, '', html, plain))
const rows = s => core.view(s).rows
const html = s => core.copy(s, rows(s)[0].id, rows(s).at(-1).id).html
const show = s => rows(s).map(r => '  '.repeat(r.level) + (r.kind ? `${r.kind}: ` : '') + (r.done ? '[x] ' : '') + text(r.text) + (r.note.length ? ` (${text(r.note)})` : ''))
const doc = `Intro with **bold**
and more.

# One

Text of [one](https://a.example/b_(c)).

- a
  - b

    more of b
- [x] c

### Deep
1. first
2. second

> wise

## Two
\`\`\`js
# no heading
  let a = 1
\`\`\`
| a | b |
|---|---|
| 1 | 2 |

---
# Three
`

test('a document becomes items, nested as its headings', () => {
  const s = paste(doc)
  assert.deepEqual(show(s), [
    'Intro with bold and more.',
    'h1: One', '  Text of one.', '  a', '    b (more of b)', '  todo: [x] c',
    '  h3: Deep', '    number: first', '    number: second', '    quote: wise',
    '  h2: Two', '    code: js (# no heading\n  let a = 1)', '    code: markdown (| a | b |\n|---|---|\n| 1 | 2 |)', '    divider: ',
    'h1: Three'])
  assert.match(html(s), /with <b>bold<\/b>/)
  assert.match(html(s), /href="https:\/\/a\.example\/b_\(c\)"/)
})

test('lines without headings are pasted as before, and so is what has a better form', () => {
  assert.deepEqual(show(paste('- a\n  - **b**\nc')), ['a', '  **b**', 'c'])
  assert.deepEqual(show(paste('# a\nb', '<ul><li>a<ul><li>b</li></ul></li></ul>')), ['a', '  b'])
  assert.deepEqual(show(paste('# a')), ['# a'])
})

test('a text that is pasted as it is becomes a code block, and one line goes into the text', () => {
  const raw = t => core.step(core.step(core.fresh(), cmd.setText(0, 'ab', 2, false)), cmd.pasteRaw(0, 1, 1, t))
  assert.deepEqual(show(raw('# x\r\n\r\n- y\n')), ['ab', 'code:  (# x\n\n- y)'])
  assert.deepEqual(show(raw('# x\n')), ['a# xb'])
  assert.deepEqual(show(raw(' \n')), ['ab'])
})

test('a page is written as a document that is read back', () => {
  const s = paste(doc), out = core.pageMarkdown(s)
  assert.equal(out, `- Intro with **bold** and more.

# One

- Text of [one](<https://a.example/b_(c)>).
- a
  - b

    more of b
- [x] c

### Deep

1. first
2. second

> wise

## Two

\`\`\`js
# no heading
  let a = 1
\`\`\`

\`\`\`markdown
| a | b |
|---|---|
| 1 | 2 |
\`\`\`

---

# Three
`)
  assert.deepEqual(show(paste(out)), show(s))
  // On the page of an item, its text is the title.
  const one = core.step(s, cmd.zoomTo(rows(s)[1].id))
  assert.match(core.pageMarkdown(one), /^# One\n\n- Text of/)
  assert.match(core.pageMarkdown(one), /\n## Two\n/)
  assert.doesNotMatch(core.pageMarkdown(one), /Three/)
  assert.equal(core.copyMarkdown(s, rows(s)[3].id, rows(s)[4].id), '- a\n  - b\n\n    more of b\n')
})

test('what looks like Markdown in a text stays a text', () => {
  const odd = ['# a', '1. b', '- c', '> d', '*e* _f_ `g` ~~h~~', '[i](https://j.example)', '![k](l)', '<m>', '\\n \\* &amp;', '---', '+ o', '[ ] p', '| q |', '===', 'r #', 'a_b_c 2*3*4', '12) s', '-', '```', '~~~t']
  let s = paste(['first', ...odd.map(() => 'x'), 'last'].join('\n'))
  rows(s).slice(1, -1).forEach((r, i) => { s = core.step(s, cmd.setText(r.id, odd[i], 0, false)) })
  const mark = '\n\n# end\n'
  assert.deepEqual(rows(paste(core.pageMarkdown(s) + mark)).slice(0, -1).map(r => text(r.text)), ['first', ...odd, 'last'])
  for (const kind of ['h2', 'quote', 'number', 'todo']) for (const t of odd) {
    let one = core.step(paste('a\nb'), cmd.setText(0, t, 0, false))
    const id = rows(one)[0].id
    one = core.step(core.step(one, cmd.setText(id, t, 0, false)), cmd.setKind(id, id, kind))
    const back = rows(paste(core.pageMarkdown(one) + mark))[0]
    assert.deepEqual([back.kind, text(back.text)], [kind, t], core.pageMarkdown(one))
  }
  for (const note of odd) {
    let one = paste('a\nb')
    one = core.step(one, cmd.setNote(rows(one)[0].id, `x\n${note}\n\n${note}`, 0, false))
    assert.equal(text(rows(paste(core.pageMarkdown(one) + mark))[0].note), `x\n${note}\n\n${note}`, core.pageMarkdown(one))
  }
})

test('styles are written so that they are read back, and the text always is', () => {
  let n = 7
  const random = k => (n = n * 48271 % 2147483647) % k
  const words = ['a', 'b c', '*', '_d', '`', '(', 'é.', '](', '``e', '<f>'], kinds = ['b', 'i', 's', 'c', 'a:https://x.example/(y)']
  const styles = s => core.pieces(rows(s)[0].raw).flatMap(p => [...p.text].map(c => `${c} ${/\s/.test(c) ? '' : p.kinds.slice().sort()}`))
  const item = (t, marks) => {
    const s = core.step(paste('a\nb'), cmd.setText(rows(paste('a\nb'))[0].id, t, 0, false)), id = rows(s)[0].id
    return marks.reduce((s, [a, b, k]) => core.step(s, cmd.style(id, a, b, k)), s)
  }
  for (let round = 0; round < 300; round++) {
    // Around whole words.
    const list = Array.from({ length: 1 + random(6) }, () => words[random(words.length)]), t = list.join(' ')
    const edge = list.map((_, i) => list.slice(0, i).join(' ').length + (i ? 1 : 0))
    const marks = Array.from({ length: random(4) }, () => { const a = random(list.length), b = a + random(list.length - a); return [edge[a], edge[b] + list[b].length, kinds[random(kinds.length)]] })
    // Code is read after links, so brackets in it can end a link.
    if (marks.some(m => m[2] === 'c') && /[\]*_(]/.test(t)) continue
    let s = item(t, marks), out = core.pageMarkdown(s)
    assert.deepEqual(styles(paste(out + '\n\n# end\n')), styles(s), `${t}\n${JSON.stringify(marks)}\n${out}`)
    // Anywhere.
    s = item(t, Array.from({ length: 4 }, () => { const a = random(t.length); return [a, a + 1 + random(t.length - a), kinds[random(kinds.length)]] }))
    out = core.pageMarkdown(s)
    assert.equal(text(rows(paste(out + '\n\n# end\n'))[0].text), t, out)
  }
})

test('very long texts', () => {
  const many = '\n'.repeat(6000), long = 'x *y* `z` '.repeat(700)
  assert.equal(rows(paste(`a${many}b`)).length, 2)
  for (const c of ['#', '-', '`', '*', '[', '>', '|', '-|', '\\', '1']) assert.ok(rows(paste(`# a\n${c.repeat(6000)}\n\n${c} b`)).length)
  const s = paste(`# a\n${long}\n\n\`\`\`\n${many}x\n\`\`\``)
  assert.equal(core.pageMarkdown(paste(core.pageMarkdown(s))), core.pageMarkdown(s))
})

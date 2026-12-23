// The log of changes in the browser's database: other tabs, closing early,
// older versions of the page and damage.
import { test, expect, stored, entries, makeOlder } from './page.js'

const row = (page, text) => page.locator('#outline .text').getByText(text, { exact: true })
const texts = page => page.$$eval('#outline .row', all => all.map(r => '  '.repeat(r.getAttribute('aria-level') - 1) + r.querySelector('.text').textContent))
const shows = (page, want) => expect.poll(() => texts(page)).toEqual(want)
const live = async page => Object.values(await stored(page)).filter(v => !v.gone).map(v => v.text).sort()
const saves = (page, want) => expect.poll(() => live(page)).toEqual(want)

async function start(page, ...lines) {
  await page.goto('/')
  for (const [i, line] of lines.entries()) {
    if (i) await page.keyboard.press('Enter')
    await page.keyboard.type(line)
  }
  await saves(page, [...lines].sort())
}
async function type(page, at, more) {
  await row(page, at).click()
  await page.keyboard.press('End')
  await page.keyboard.type(more)
}

test.beforeEach(async ({ page }) => { page.on('pageerror', e => { throw e }) })

test('a change stores only the items that it touched', async ({ page }) => {
  await start(page, 'a', 'b', 'c')
  const before = (await entries(page)).changes.at(-1).n
  await type(page, 'b', '!')
  await saves(page, ['a', 'b!', 'c'])
  const after = (await entries(page)).changes.filter(c => c.n > before)
  expect(after.map(c => c.versions.map(v => v.text))).toEqual([['b!']])
  await page.keyboard.press('Alt+Shift+ArrowUp')
  await shows(page, ['b!', 'a', 'c'])
})

test('changes in two tabs at the same time are both kept', async ({ page, context }) => {
  await start(page, 'a', 'b', 'c')
  const other = await context.newPage()
  await other.goto('/')
  // Neither tab knows about the change of the other when it saves.
  for (let i = 0; i < 5; i++) {
    await Promise.all([type(page, 'a' + 'x'.repeat(i), 'x'), type(other, 'c' + 'y'.repeat(i), 'y')])
    const want = ['a' + 'x'.repeat(i + 1), 'b', 'c' + 'y'.repeat(i + 1)]
    await shows(page, want)
    await shows(other, want)
  }
  await saves(page, ['axxxxx', 'b', 'cyyyyy'])
  // The numbers have no gaps, so every change was added by one tab.
  const n = (await entries(page)).changes.map(c => c.n)
  expect(n).toEqual(n.map((_, i) => i + n[0]))
  await page.reload()
  await shows(page, ['axxxxx', 'b', 'cyyyyy'])
})

test('typing goes on at the same place when another tab adds an item', async ({ page, context }) => {
  await start(page, 'a', 'b')
  const other = await context.newPage()
  await other.goto('/')
  await row(page, 'b').click()
  await page.keyboard.press('Home')
  await row(other, 'a').click()
  await other.keyboard.press('Home')
  await other.keyboard.press('Enter')
  await other.keyboard.type('new')
  await expect.poll(async () => (await texts(page)).length).toBe(3)
  await page.keyboard.type('-')
  await expect(row(page, '-b')).toBeVisible()
})

test('what was typed just before closing is not lost', async ({ page, context }) => {
  await start(page, 'a')
  const other = await context.newPage()
  await other.goto('/')
  await page.bringToFront()
  await page.keyboard.type('b')
  await page.reload()
  await shows(page, ['ab'])
  await shows(other, ['ab'])
  // The same if the database never gets it.
  await page.evaluate(() => { IDBObjectStore.prototype.add = () => { throw new Error('closed') } })
  await page.keyboard.press('End')
  await page.keyboard.type('c')
  await page.reload()
  await shows(page, ['abc'])
  await expect.poll(() => page.evaluate(() => Object.keys(localStorage).filter(k => k.includes('tail')))).toEqual([])
  await saves(page, ['abc'])
})

test('an outline from an older version is taken over, and its text stays', async ({ page, context }) => {
  await start(page, 'a', 'b')
  await makeOlder(page)
  const old = await page.evaluate(() => localStorage.getItem('bulletproof.outline'))
  await page.goto('/')
  await shows(page, ['a', 'b'])
  await type(page, 'b', '!')
  await saves(page, ['a', 'b!'])
  await page.reload()
  await shows(page, ['a', 'b!'])
  expect(await page.evaluate(() => localStorage.getItem('bulletproof.outline'))).toBe(old)
  await expect(page.locator('.notice')).toHaveCount(0)
  // A tab with the older version is still open, and stores something.
  const other = await context.newPage()
  await other.goto('/LICENSE.txt')
  await other.evaluate(() => localStorage.setItem('bulletproof.outline', localStorage.getItem('bulletproof.outline').replace('"a"', '"late"')))
  await expect(page.locator('.notice')).toContainText('older version')
  const [file] = await Promise.all([page.waitForEvent('download'), page.getByRole('button', { name: 'Download them' }).click()])
  expect(file.suggestedFilename()).toBe('bulletproof-other-tab.opml')
  await page.reload()
  await expect(page.locator('.notice')).toHaveCount(0)
})

/** Writes changes into the database. */
const put = (page, changes) => page.evaluate(async changes => {
  const r = indexedDB.open('bulletproof', 1)
  await new Promise(yes => { r.onsuccess = yes })
  const t = r.result.transaction('changes', 'readwrite')
  for (const c of changes) t.objectStore('changes').put(c)
  await new Promise(yes => { t.oncomplete = yes })
  r.result.close()
}, changes)

test('old changes are put together in a checkpoint', async ({ page, context }) => {
  await start(page, 'a')
  const other = await context.newPage()
  await other.goto('/')
  // Many small changes, as if they had been made over a long time.
  for (let round = 0; round < 2; round++) {
    const v = Object.values(await stored(page))[0], n = (await entries(page)).changes.at(-1).n
    await put(page, Array.from({ length: 600 }, (_, i) => ({ n: n + i + 1, versions: [{ ...v, n: v.n + i + 1, text: 'a' + (i + 1) }] })))
    await page.reload()
    await shows(page, ['a600'])
    await type(page, 'a600', '!')
    await expect.poll(async () => (await entries(page)).checkpoints.at(-1).n).toBe(n + 601)
    await page.keyboard.press('Backspace')
    await saves(page, ['a600'])
  }
  const { changes, checkpoints } = await entries(page)
  expect(checkpoints.length).toBe(2)
  expect(changes[0].n).toBe(checkpoints[0].n + 1)
  // A tab that missed all of it catches up.
  await type(page, 'a600', '?')
  await shows(other, ['a600?'])
  await page.reload()
  await shows(page, ['a600?'])
})

test('damage to one entry does not take the rest with it', async ({ page }) => {
  await start(page, 'a', 'b')
  await type(page, 'b', '!')
  await saves(page, ['a', 'b!'])
  const n = (await entries(page)).changes.at(-1).n
  await put(page, [{ n, versions: [{ id: 'oops' }] }])
  await page.reload()
  await expect(page.locator('.notice')).toContainText('could not be read')
  await shows(page, ['a', 'b'])
  expect(await page.evaluate(() => localStorage.getItem('bulletproof.damaged'))).toContain('oops')
  await page.reload()
  await shows(page, ['a', 'b'])
  await expect(page.locator('.notice')).toHaveCount(0)
})

test('the page says when nothing can be stored', async ({ page }) => {
  await page.addInitScript(() => { IDBFactory.prototype.open = () => { throw new Error('blocked') } })
  await page.goto('/')
  await page.keyboard.type('a')
  await shows(page, ['a'])
  await expect(page.locator('.notice')).toContainText('not being saved')
})

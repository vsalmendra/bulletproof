// Saving to Google Drive, with a Drive that only exists here.
import { test, expect, entries, wait } from './page.js'
import { makeDrive } from './drive.js'

const row = (page, text) => page.locator('#outline .text').getByText(text, { exact: true })
const texts = page => page.$$eval('#outline .row', all => all.map(r => '  '.repeat(r.getAttribute('aria-level') - 1) + r.querySelector('.text').textContent))
const shows = (page, want) => expect.poll(() => texts(page), { timeout: 10000 }).toEqual(want)
const names = drive => drive.all.map(f => f.name)
const saveNow = async page => {
  await page.locator('#drive').click()
  await page.getByRole('button', { name: 'Save now' }).click()
}
async function write(page, ...lines) {
  for (const [i, line] of lines.entries()) {
    if (i) await page.keyboard.press('Enter')
    await page.keyboard.type(line)
  }
}
async function type(page, at, more) {
  await row(page, at).click()
  await page.keyboard.press('End')
  await page.keyboard.type(more)
}
async function connect(page, timeout = 5000) {
  await page.locator('#more').click()
  await page.getByRole('menuitem', { name: 'Save to Google Drive…' }).click()
  await page.getByRole('button', { name: 'Connect' }).click()
  await expect(page.locator('#drive')).toHaveAttribute('title', /^Saved to Google Drive/, { timeout })
}

let drive, devices
test.beforeEach(({}) => { drive = makeDrive(); devices = [] })
test.afterEach(async () => { for (const c of devices) await c.close() })
/** A browser on another device. */
async function device(browser) {
  const context = await browser.newContext()
  devices.push(context)
  await drive.attach(context)
  const page = wait(await context.newPage())
  page.on('pageerror', e => { throw e })
  await page.goto('/')
  return page
}

test('nothing goes to Google before connecting', async ({ browser }) => {
  const page = await device(browser), asked = []
  page.on('request', r => { if (!r.url().startsWith('http://localhost')) asked.push(r.url()) })
  await write(page, 'a')
  await page.reload()
  await page.waitForTimeout(300)
  expect(asked).toEqual([])
  await expect(page.locator('#drive')).toBeHidden()
})

test('each change is a file, and another device gets them', async ({ browser }) => {
  const one = await device(browser)
  await write(one, 'a', 'b')
  await connect(one)
  expect(await one.evaluate(() => [asked.scope, asked.login_hint])).toEqual(['https://www.googleapis.com/auth/drive.file', undefined])
  expect(names(drive)).toEqual(['change 1.json'])
  await type(one, 'b', '!')
  await expect.poll(() => names(drive), { timeout: 10000 }).toEqual(['change 1.json', 'change 2.json'])
  expect(drive.byName('change 2.json').versions.map(v => v.text)).toEqual(['b!'])

  // The empty line that a new page starts with is not added to the outline.
  const two = await device(browser)
  await connect(two)
  await shows(two, ['a', 'b!'])
  expect(names(drive)).toEqual(['change 1.json', 'change 2.json'])
  await type(two, 'a', '?')
  await saveNow(two)
  await expect.poll(() => names(drive).length).toBe(3)
  await saveNow(one)
  await shows(one, ['a?', 'b!'])
  // Nobody sends back what it got.
  await one.waitForTimeout(5000)
  expect(names(drive).length).toBe(3)
})

test('two devices that write at the same time', async ({ browser }) => {
  const one = await device(browser)
  await write(one, 'a', 'b', 'c')
  await connect(one)
  const two = await device(browser)
  await connect(two)
  await shows(two, ['a', 'b', 'c'])
  // Both change b, and another item each, without knowing of the other.
  await type(one, 'a', '1')
  await type(one, 'b', '1')
  await type(two, 'c', '2')
  await type(two, 'b', '2')
  await one.waitForTimeout(500)
  await Promise.all([saveNow(one), saveNow(two)])
  await expect.poll(() => names(drive).length).toBeGreaterThanOrEqual(3)
  await one.waitForTimeout(500)
  await saveNow(one)
  await saveNow(two)
  await expect.poll(async () => JSON.stringify(await texts(one)) === JSON.stringify(await texts(two))).toBe(true)
  const [a, b, c] = await texts(one)
  expect([a, c]).toEqual(['a1', 'c2'])
  expect(['b1', 'b2']).toContain(b)
  // One file for each number: only one device could write it.
  expect(new Set(names(drive)).size).toBe(names(drive).length)
  await two.reload()
  await shows(two, ['a1', b, 'c2'])
})

test('nothing is lost if Google accepts the same change twice', async ({ browser }) => {
  const one = await device(browser)
  await write(one, 'a', 'b', 'c')
  await connect(one)
  const two = await device(browser)
  await connect(two)
  const three = await device(browser)
  await connect(three)
  await shows(three, ['a', 'b', 'c'])
  await type(one, 'a', '1')
  await saveNow(one)
  await expect.poll(() => names(drive).length).toBe(2)
  await saveNow(three) // it reads what will be gone
  await shows(three, ['a1', 'b', 'c'])
  // Two did not see that file yet, and its own takes the place of it.
  let id = drive.all.find(f => f.name === 'change 2.json').id
  drive.broken = (q, act, fail, route, context) => {
    if (!id || context !== two.context()) return 'go on'
    if (q.url().includes(`/files/${id}`)) return fail(404)
    if (q.method() === 'POST' && q.url().includes('/upload')) { drive.files.delete(id); id = null }
    return 'go on'
  }
  await type(two, 'c', '2')
  await saveNow(two)
  for (const page of [one, two, three]) {
    await expect.poll(async () => { await saveNow(page); return texts(page) }, { timeout: 15000 }).toEqual(['a1', 'b', 'c2'])
  }
  const four = await device(browser)
  await connect(four)
  await shows(four, ['a1', 'b', 'c2'])
})

test('undo takes back only what this device did', async ({ browser }) => {
  const one = await device(browser)
  await write(one, 'a', 'b')
  await connect(one)
  const two = await device(browser)
  await connect(two)
  await shows(two, ['a', 'b'])
  await type(one, 'a', '1')
  await type(two, 'b', '2')
  await saveNow(two)
  await expect.poll(() => names(drive).length).toBe(2)
  await saveNow(one)
  await shows(one, ['a1', 'b2'])
  await one.keyboard.press('Control+Z')
  await shows(one, ['a', 'b2'])
  await saveNow(one)
  await expect.poll(async () => { await saveNow(two); return texts(two) }, { timeout: 15000 }).toEqual(['a', 'b2'])
})

test('two outlines are put together', async ({ browser }) => {
  const one = await device(browser), two = await device(browser)
  await write(one, 'a')
  await connect(one)
  await write(two, 'b')
  await connect(two)
  await expect.poll(async () => (await texts(two)).sort()).toEqual(['a', 'b'])
  await saveNow(one)
  await expect.poll(async () => (await texts(one)).sort()).toEqual(['a', 'b'])
})

test('when the approval ends, changes wait for the next one', async ({ browser }) => {
  const page = await device(browser)
  await write(page, 'a')
  await connect(page)
  await page.evaluate(() => {
    const s = JSON.parse(localStorage.getItem('bulletproof.drive'))
    localStorage.setItem('bulletproof.drive', JSON.stringify({ ...s, token: 'ended' }))
  })
  await page.reload()
  await expect(page.locator('#drive')).toHaveText('Reconnect')
  await type(page, 'a', 'b')
  await page.waitForTimeout(500)
  await page.evaluate(() => { window.refuse = true })
  await page.locator('#drive').click()
  await expect(page.locator('.notice')).toContainText('was closed')
  await page.evaluate(() => { window.refuse = false })
  await page.getByRole('button', { name: 'Try again' }).click()
  await expect.poll(() => drive.byName('change 2.json')?.versions.map(v => v.text)).toEqual(['ab'])
  expect(await page.evaluate(() => asked.login_hint)).toBe('someone@example.com')
  await expect(page.locator('.notice')).toHaveCount(0)
  await expect(page.locator('#drivetext')).toHaveText('')
})

test('an upload whose answer got lost is not repeated', async ({ browser }) => {
  const page = await device(browser)
  await write(page, 'a')
  await connect(page)
  let lost = 0
  drive.broken = async (q, act, fail, route) => {
    if (lost || !q.url().includes('/upload')) return 'go on'
    lost++
    const plain = route.fulfill
    route.fulfill = () => route.abort()
    await act()
    route.fulfill = plain
  }
  await type(page, 'a', 'b')
  await page.waitForTimeout(500)
  await saveNow(page)
  await expect(page.locator('#drive')).toHaveText('Offline')
  expect(names(drive)).toEqual(['change 1.json', 'change 2.json'])
  await saveNow(page)
  await expect(page.locator('#drivetext')).toHaveText('')
  await page.waitForTimeout(5000)
  expect(names(drive)).toEqual(['change 1.json', 'change 2.json'])
  await shows(page, ['ab'])
})

test('Google asks to slow down, and then says that it is full', async ({ browser }) => {
  const page = await device(browser)
  await write(page, 'a')
  await connect(page)
  let busy = 0
  drive.broken = (q, act, fail) => busy++ ? 'go on' : fail(403, 'userRateLimitExceeded')
  await type(page, 'a', 'b')
  await expect.poll(() => names(drive).length, { timeout: 15000 }).toBe(2)
  drive.broken = (q, act, fail) => q.url().includes('/upload') ? fail(403, 'storageQuotaExceeded') : 'go on'
  await type(page, 'ab', 'c')
  await expect(page.locator('#drive')).toHaveAttribute('title', /full/, { timeout: 10000 })
  await shows(page, ['abc'])
})

test('checkpoints are written, and old files are removed', async ({ browser }) => {
  test.slow() // hundreds of files
  const one = await device(browser)
  await write(one, 'a')
  await connect(one)
  // Many changes, as if another device had made them.
  const first = drive.byName('change 1.json'), folder = drive.folder.id, v = first.versions[0]
  let next = first.next
  for (let n = 2; n <= 600; n++) {
    drive.files.set(next, { id: next, name: `change ${n}.json`, mimeType: 'application/json', parents: [folder], createdTime: new Date(Date.UTC(2026, 0, 2) + n).toISOString(),
      content: { format: 1, n, next: 'x' + n, versions: [{ ...v, n: v.n + n, text: 'a' + n }] } })
    next = 'x' + n
  }
  await one.reload() // it lists the folder, instead of going from file to file
  await expect.poll(() => texts(one), { timeout: 30000 }).toEqual(['a600'])
  await expect.poll(() => names(drive).at(-1), { timeout: 10000 }).toBe('checkpoint 600.json')
  drive.clock = 40 * 86400000
  await type(one, 'a600', '!')
  await expect.poll(() => names(drive).at(-1), { timeout: 10000 }).toBe('change 601.json')
  drive.reads = 0
  const two = await device(browser)
  await connect(two)
  await shows(two, ['a600!'])
  expect(drive.reads).toBeLessThan(6) // the checkpoint and what came after it
  // The checkpoint is old enough now, so what it covers can go.
  await expect.poll(() => names(drive).length, { timeout: 15000 }).toBeLessThan(590)
  expect(names(drive).slice(-2)).toEqual(['checkpoint 600.json', 'change 601.json'])
  expect(names(drive)).not.toContain('change 1.json')
  const three = await device(browser)
  await connect(three)
  await shows(three, ['a600!'])
})

test('a large outline', async ({ browser }) => {
  const page = await device(browser)
  await page.evaluate(() => {
    const d = new DataTransfer()
    d.setData('text/plain', Array.from({ length: 5000 }, (_, i) => `Item ${i} ${'x'.repeat(800)}`).join('\n'))
    document.activeElement.dispatchEvent(new ClipboardEvent('paste', { clipboardData: d, bubbles: true, cancelable: true }))
  })
  await expect.poll(async () => (await entries(page)).changes.length).toBeGreaterThan(0)
  await connect(page, 20000)
  expect(drive.byName('change 1.json').versions.filter(v => !v.gone).length).toBe(5000)
})

test('saving there can be stopped, and started again', async ({ browser }) => {
  const page = await device(browser)
  await write(page, 'a')
  await connect(page)
  await page.locator('#drive').click()
  await page.getByRole('button', { name: 'Stop saving there' }).click()
  await expect(page.locator('#drive')).toBeHidden()
  await type(page, 'a', 'b')
  await page.waitForTimeout(5000)
  expect(names(drive)).toEqual(['change 1.json'])
  await connect(page)
  await expect.poll(() => names(drive)).toEqual(['change 1.json', 'change 2.json'])
  // Someone deletes the folder: a new one gets everything.
  drive.files.clear()
  await page.reload()
  await expect.poll(() => drive.byName('change 1.json')?.versions.map(v => v.text), { timeout: 10000 }).toEqual(['ab'])
})

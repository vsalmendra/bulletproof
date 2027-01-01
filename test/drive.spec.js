// Saving to Google Drive, with a Drive that only exists here.
import { test, expect, wait } from './page.js'
import { execFileSync } from 'node:child_process'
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
  await page.getByRole('button', { name: 'Connect Google Drive' }).click()
  await expect(page.locator('#drive')).toHaveAttribute('title', /^Saved to Google Drive/, { timeout })
}

/** Makes the outline that a version without Google Drive left in the browser. */
async function had(page, ...lines) {
  await page.evaluate(() => {
    localStorage.setItem('bulletproof.outlines', JSON.stringify([{ id: '', name: 'My outline', account: 'x', folder: 'x', main: true }]))
  })
  await page.reload()
  await write(page, ...lines)
  await page.waitForTimeout(500)
  await forgetList(page)
}
const forgetList = async page => {
  await page.goto('/LICENSE.txt')
  await page.evaluate(() => { for (const k of ['outlines', 'open', 'sync', 'tokens']) { localStorage.removeItem('bulletproof.' + k); sessionStorage.removeItem('bulletproof.' + k) } })
  await page.goto('/')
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
  await had(page, 'a')
  await page.reload()
  await page.waitForTimeout(300)
  expect(asked).toEqual([])
  await expect(page.locator('#drive')).toBeHidden()
})

test('each change is a file, and another device gets them', async ({ browser }) => {
  const one = await device(browser)
  await had(one, 'a', 'b')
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
  await had(one, 'a', 'b', 'c')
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
  await had(one, 'a', 'b', 'c')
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
  await had(one, 'a', 'b')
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

test('when the approval ends, changes wait for the next one', async ({ browser }) => {
  const page = await device(browser)
  await had(page, 'a')
  await connect(page)
  await page.evaluate(() => {
    const all = JSON.parse(localStorage.getItem('bulletproof.tokens'))
    for (const t of Object.values(all)) t.token = 'ended'
    localStorage.setItem('bulletproof.tokens', JSON.stringify(all))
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
  await had(page, 'a')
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
  await had(page, 'a')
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
  await had(one, 'a')
  await connect(one)
  // Many changes, as if another device had made them.
  const first = drive.byName('change 1.json'), folder = drive.folder.id, v = first.versions[0]
  let next = first.next
  for (let n = 2; n <= 600; n++) {
    drive.files.set(next, { id: next, name: `change ${n}.json`, mimeType: 'application/json', parents: [folder], owner: 'someone@example.com', createdTime: new Date(Date.UTC(2026, 0, 2) + n).toISOString(),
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

test('an older state on Google Drive is noticed, and saved again', async ({ browser }) => {
  const page = await device(browser)
  await connect(page)
  await write(page, 'one')
  await saveNow(page)
  await isSaved(page)
  await type(page, 'one', ' two')
  await saveNow(page)
  await isSaved(page)
  const count = () => names(drive).filter(n => n.startsWith('change')).length
  await expect.poll(count).toBeGreaterThan(1)
  // Someone deletes the last change.
  const last = drive.all.at(-1)
  drive.files.delete(last.id)
  await page.clock.install()
  await page.reload()
  await expect.poll(async () => { await page.clock.fastForward(31000); return page.locator('#notices').textContent() }, { timeout: 20000 }).toContain('Google Drive has an older state')
  await shows(page, ['one two'])
  await page.getByRole('button', { name: 'Save it there again' }).click()
  await expect(page.locator('#notices')).not.toContainText('older state')
  await isSaved(page)
  expect(names(drive).some(n => n.startsWith('checkpoint'))).toBe(true)
  const two = await device(browser)
  await connect(two)
  await shows(two, ['one two'])
})

test('a large outline', async ({ browser }) => {
  const page = await device(browser)
  await connect(page)
  await page.evaluate(() => {
    const d = new DataTransfer()
    d.setData('text/plain', Array.from({ length: 5000 }, (_, i) => `Item ${i} ${'x'.repeat(800)}`).join('\n'))
    document.activeElement.dispatchEvent(new ClipboardEvent('paste', { clipboardData: d, bubbles: true, cancelable: true }))
  })
  await expect.poll(() => drive.byName('change 2.json')?.versions.filter(v => !v.gone).length, { timeout: 20000 }).toBe(5000)
})

// ----- Several outlines -----

const menu = async (page, item) => {
  await page.locator('#crumbs .which').click()
  await page.getByRole('menuitem', { name: item }).click()
}
const listed = async page => {
  await page.locator('#crumbs .which').click()
  const all = await page.$$eval('#menu .checked, #menu button', b => b.map(x => x.textContent))
  await page.keyboard.press('Escape')
  return all.slice(0, all.indexOf('New outline…'))
}
const isOpen = (page, name) => expect(page.locator('#crumbs .which')).toHaveText(name)
const isSaved = page => expect(page.locator('#drive')).toHaveAttribute('title', /^Saved to Google Drive/, { timeout: 10000 })
async function create(page, name, account) {
  await menu(page, 'New outline…')
  await page.getByLabel('Name').fill(name)
  if (account !== undefined) await page.getByLabel('Google account').selectOption(account)
  await page.getByRole('button', { name: 'Create' }).click()
  await isOpen(page, name)
  await isSaved(page)
}
/** What was written in the files of a folder, without the order. */
const written = (drive, folder) => [...new Set(drive.inside(folder).flatMap(f => f.content.versions).map(v => v.text).filter(Boolean))].sort()

test('it has to be connected before anything can be written', async ({ browser }) => {
  const page = await device(browser)
  await expect(page.locator('#gate h1')).toHaveText('Welcome to Bulletproof')
  await expect(page.locator('#gate').getByRole('link', { name: 'No warranty' })).toHaveAttribute('href', 'about.html#warranty')
  await page.keyboard.type('a')
  await page.locator('#outline .text').click({ force: true, timeout: 1000 }).catch(() => {})
  await page.keyboard.type('b')
  await page.keyboard.press('Control+Z')
  await shows(page, [''])
  await connect(page)
  await expect(page.locator('#gate')).toBeHidden()
  await write(page, 'c')
  await shows(page, ['c'])
  await expect.poll(() => written(drive, 'Bulletproof'), { timeout: 10000 }).toEqual(['c'])
})

test('an outline that was never connected can be read and downloaded', async ({ browser }) => {
  const page = await device(browser)
  await had(page, 'a', 'b')
  await shows(page, ['a', 'b'])
  const file = page.waitForEvent('download')
  await page.getByRole('button', { name: 'Download it' }).click()
  expect((await file).suggestedFilename()).toMatch(/opml$/)
  await page.locator('#more').click()
  await expect(page.getByRole('menuitem', { name: 'Restore from backup…' })).toHaveCount(0)
  await expect(page.getByRole('menuitem', { name: 'Download backup' })).toBeVisible()
})

test('each outline has its own folder, and another device finds them', async ({ browser }) => {
  const one = await device(browser)
  await connect(one)
  await write(one, 'home')
  await create(one, 'Work')
  await shows(one, [''])
  await write(one, 'job')
  await expect.poll(() => written(drive, 'Bulletproof – Work'), { timeout: 10000 }).toEqual(['job'])
  expect(written(drive, 'Bulletproof')).toEqual(['home'])
  await one.reload()
  await isOpen(one, 'Work')
  await shows(one, ['job'])
  await menu(one, 'My outline')
  await isOpen(one, 'My outline')
  await shows(one, ['home'])

  const two = await device(browser)
  await connect(two)
  await shows(two, ['home'])
  expect(await listed(two)).toEqual(['My outline', 'Work'])
  await menu(two, 'Work')
  await shows(two, ['job'])
  await type(two, 'job', '!')
  await expect.poll(() => written(drive, 'Bulletproof – Work'), { timeout: 10000 }).toEqual(['job', 'job!'])

  await menu(two, 'Rename…')
  await two.getByLabel('Name').fill('Office')
  await two.keyboard.press('Enter')
  await isOpen(two, 'Office')
  await expect.poll(() => drive.folders.map(f => f.name)).toEqual(['Bulletproof', 'Bulletproof – Office'])
  await one.reload()
  await expect.poll(() => listed(one)).toEqual(['My outline', 'Office'])
  // Undo and going back stay in the outline that is open.
  await one.locator('#outline .handle').click()
  await expect(one.locator('#title')).toBeVisible()
  await menu(one, 'Office')
  await shows(one, ['job!'])
  await one.goBack()
  await shows(one, ['job!'])
  await isOpen(one, 'Office')
})

test('changes that wait are sent while another outline is open', async ({ browser }) => {
  const page = await device(browser)
  await connect(page)
  await create(page, 'Work')
  drive.broken = (q, act, fail, route) => route.abort()
  await write(page, 'job')
  await menu(page, 'My outline')
  await isOpen(page, 'My outline')
  await expect(page.locator('#crumbs .which')).toHaveAttribute('title', /Not on Google Drive yet: “Work”/)
  await page.locator('#crumbs .which').click()
  await expect(page.locator('#menu button').nth(1)).toHaveText('Worknot on Google Drive yet')
  await page.keyboard.press('Escape')
  drive.broken = null
  await page.evaluate(() => dispatchEvent(new Event('online')))
  await expect.poll(() => written(drive, 'Bulletproof – Work'), { timeout: 10000 }).toEqual(['job'])
  expect(written(drive, 'Bulletproof')).toEqual([])
  await expect(page.locator('#crumbs .which')).toHaveAttribute('title', 'Outlines')
  await menu(page, 'Work')
  await shows(page, ['job'])
})

test('an outline that was here before keeps to itself', async ({ browser }) => {
  const one = await device(browser)
  await had(one, 'a')
  await connect(one)
  const two = await device(browser)
  await had(two, 'b')
  await connect(two)
  await isOpen(two, 'Outline from this browser')
  await shows(two, ['b'])
  expect(await listed(two)).toEqual(['Outline from this browser', 'My outline'])
  expect(written(drive, 'Bulletproof')).toEqual(['a'])
  expect(written(drive, 'Bulletproof – Outline from this browser')).toEqual(['b'])
})

test('outlines in two accounts never mix', async ({ browser }) => {
  const page = await device(browser)
  await connect(page)
  await write(page, 'home')
  await page.evaluate(() => { window.chosen = 'other@example.com' })
  await create(page, 'Work', '')
  await write(page, 'job')
  await isSaved(page)
  await expect.poll(() => written(drive, 'Bulletproof – Work'), { timeout: 10000 }).toEqual(['job'])
  expect(drive.folders.map(f => [f.name, f.owner])).toEqual([['Bulletproof', 'someone@example.com'], ['Bulletproof – Work', 'other@example.com']])
  expect(await listed(page)).toEqual(['My outlinesomeone@example.com', 'Workother@example.com'])

  // The approval ends, and the user picks the wrong account.
  await page.evaluate(() => localStorage.removeItem('bulletproof.tokens'))
  await page.reload()
  await expect(page.locator('#drive')).toHaveText('Reconnect')
  await type(page, 'job', '!')
  await page.evaluate(() => { window.chosen = 'someone@example.com' })
  await page.locator('#drive').click()
  await expect(page.locator('.notice')).toContainText('this outline is saved in the Google Drive of other@example.com')
  await expect(page.locator('#drive')).toHaveText('Reconnect')
  await page.waitForTimeout(4500)
  expect(written(drive, 'Bulletproof')).toEqual(['home'])
  expect(written(drive, 'Bulletproof – Work')).toEqual(['job'])
  await page.evaluate(() => { window.chosen = undefined })
  await page.getByRole('button', { name: 'Try again' }).click()
  await isSaved(page)
  await expect.poll(() => written(drive, 'Bulletproof – Work')).toEqual(['job', 'job!'])
  // Every file is with its own folder's account.
  for (const f of drive.all) expect(f.owner).toBe(drive.files.get(f.parents[0]).owner)

  // Another device adds the second account.
  const two = await device(browser)
  await connect(two)
  expect(await listed(two)).toEqual(['My outline'])
  await two.evaluate(() => { window.chosen = 'other@example.com' })
  await menu(two, 'Add outlines of another account…')
  await expect(two.locator('#menu')).toContainText('Work')
  await two.getByRole('menuitem', { name: 'Work' }).click()
  await shows(two, ['job!'])
})

test('a deleted outline goes to the trash, and other devices ask', async ({ browser }) => {
  const one = await device(browser)
  await connect(one)
  await write(one, 'home')
  await create(one, 'Work')
  await write(one, 'job')
  await expect.poll(() => written(drive, 'Bulletproof – Work'), { timeout: 10000 }).toEqual(['job'])
  const two = await device(browser)
  await connect(two)
  await menu(two, 'Work')
  await shows(two, ['job'])

  const other = wait(await one.context().newPage())
  await other.goto('/')
  await isOpen(other, 'Work')
  await menu(one, 'Delete…')
  await one.getByRole('button', { name: 'Delete' }).click()
  for (const page of [one, other]) {
    await isOpen(page, 'My outline')
    await shows(page, ['home'])
    expect(await listed(page)).toEqual(['My outline'])
  }
  expect(await one.evaluate(async () => (await indexedDB.databases()).map(d => d.name))).toEqual(['bulletproof'])
  expect(drive.folders.map(f => f.name)).toEqual(['Bulletproof'])

  await type(two, 'job', '!')
  await expect(two.locator('.notice')).toContainText('was deleted from Google Drive', { timeout: 10000 })
  await expect(two.locator('#drive')).toHaveText('Deleted')
  expect(drive.folders.length).toBe(1) // nothing brings it back by itself
  await two.reload()
  await shows(two, ['job!'])
  await two.getByRole('button', { name: 'Save it to Google Drive again' }).click()
  await isSaved(two)
  expect(written(drive, 'Bulletproof – Work')).toEqual(['job!'])
  await expect(two.locator('.notice')).toHaveCount(0)

  drive.folders.find(f => f.name.endsWith('Work')).trashed = true
  await saveNow(two)
  await two.getByRole('button', { name: 'Delete it here too' }).click()
  await two.getByRole('button', { name: 'Delete', exact: true }).click()
  await isOpen(two, 'My outline')
  await shows(two, ['home'])
})

// ----- The move from one outline to several -----

/** Leaves in the browser what the version before several outlines had. */
async function goOlder(page, more = {}) {
  await page.waitForTimeout(500)
  await page.goto('/LICENSE.txt')
  await page.evaluate(more => {
    const get = k => JSON.parse(localStorage.getItem('bulletproof.' + k)), [e] = get('outlines'), t = get('tokens')[e.account]
    localStorage.setItem('bulletproof.drive', JSON.stringify({ on: true, account: e.account, ...t, state: 'saved', at: get('sync').at, message: '', ...more }))
    for (const k of ['outlines', 'open', 'sync', 'tokens']) { localStorage.removeItem('bulletproof.' + k); sessionStorage.removeItem('bulletproof.' + k) }
  }, more)
}

test('two devices of the older version move at the same time', async ({ browser }) => {
  const one = await device(browser)
  await connect(one)
  await write(one, 'a', 'b', 'c')
  await expect.poll(() => written(drive, 'Bulletproof'), { timeout: 10000 }).toEqual(['a', 'b', 'c'])
  const two = await device(browser)
  await connect(two)
  await shows(two, ['a', 'b', 'c'])
  const folder = drive.folder.id, before = names(drive).length
  await type(two, 'b', '2')
  await Promise.all([goOlder(one), goOlder(two)])
  await Promise.all([one.goto('/'), two.goto('/')])
  for (const page of [one, two]) {
    await expect(page.locator('#gate')).toBeHidden()
    await isOpen(page, 'My outline')
    await isSaved(page)
  }
  await expect.poll(async () => { await saveNow(one); return texts(one) }, { timeout: 10000 }).toEqual(['a', 'b2', 'c'])
  await shows(two, ['a', 'b2', 'c'])
  // The same folder, and only the change that was waiting.
  expect(drive.folders.map(f => f.id)).toEqual([folder])
  expect(names(drive).length).toBeLessThanOrEqual(before + 1)
})

test('moving without a connection, without an approval, and without a known account', async ({ browser }) => {
  const page = await device(browser)
  await connect(page)
  await write(page, 'a')
  await isSaved(page)
  await goOlder(page, { token: null, state: 'sign-in', account: '' })
  drive.broken = (q, act, fail, route) => route.abort()
  await page.goto('/')
  await expect(page.locator('#gate')).toBeHidden()
  await expect(page.locator('#drive')).toHaveText('Reconnect')
  expect(await page.evaluate(() => JSON.parse(localStorage.getItem('bulletproof.sync')).at)).toBeGreaterThan(0)
  await type(page, 'a', 'b')
  await page.reload()
  await shows(page, ['ab'])
  drive.broken = null
  // Not in this account, so nothing is written there.
  await page.evaluate(() => { window.chosen = 'other@example.com' })
  await page.locator('#drive').click()
  await expect(page.locator('.notice')).toContainText('not in the Google Drive of other@example.com')
  expect(drive.folders.length).toBe(1)
  await page.evaluate(() => { window.chosen = undefined })
  await page.getByRole('button', { name: 'Try again' }).click()
  await isSaved(page)
  await expect.poll(() => written(drive, 'Bulletproof')).toContain('ab')
  expect(drive.folders.map(f => f.owner)).toEqual(['someone@example.com'])
})

test('an outline for which saving was stopped goes back to its folder', async ({ browser }) => {
  const page = await device(browser)
  await connect(page)
  await write(page, 'a')
  await expect.poll(() => written(drive, 'Bulletproof'), { timeout: 10000 }).toEqual(['a'])
  await goOlder(page, { on: false, token: null, account: '', state: '' })
  await page.goto('/')
  await expect(page.locator('#gate h1')).toHaveText('Connect your Google Drive')
  await connect(page)
  await isOpen(page, 'My outline')
  expect(drive.folders.length).toBe(1)
  await shows(page, ['a'])
})

// ----- Clearing all data -----

const clear = async page => {
  await page.locator('#more').click()
  await page.getByRole('menuitem', { name: 'Clear all data…' }).click()
}
const press = (page, name) => page.locator('dialog').getByRole('button', { name, exact: true }).click()
/** What this browser has of the app. */
const left = page => page.evaluate(async () => [
  ...(await indexedDB.databases()).map(d => d.name), ...Object.keys(localStorage), ...Object.keys(sessionStorage),
].filter(k => k.startsWith('bulletproof')))

/** A device with outlines in two accounts. */
async function withTwo(browser) {
  const page = await device(browser)
  await connect(page)
  await write(page, 'home')
  await page.evaluate(() => { window.chosen = 'other@example.com' })
  await create(page, 'Work', '')
  await write(page, 'job é')
  await expect.poll(() => written(drive, 'Bulletproof – Work'), { timeout: 10000 }).toEqual(['job é'])
  return page
}

test('everything is downloaded, and then cleared in this browser', async ({ browser }, info) => {
  const page = await withTwo(browser)
  const old = await left(page)
  const other = wait(await page.context().newPage())
  await other.goto('/')
  await clear(page)
  const wanted = page.waitForEvent('download')
  await press(page, 'Download everything')
  const file = await wanted
  expect(file.suggestedFilename()).toMatch(/^bulletproof-[\d-]+\.zip$/)
  const to = info.outputPath('all.zip')
  await file.saveAs(to)
  const python = (...args) => execFileSync('python3', args, { encoding: 'utf8' })
  const read = python('-c', 'import sys, zipfile\nz = zipfile.ZipFile(sys.argv[1])\nassert z.testzip() is None\nfor n in z.namelist(): print(n, z.read(n).decode())', to)
  expect(read).toMatch(/^My outline\.opml [^]*text="home"[^]*\nWork\.opml [^]*text="job é"/)
  await expect(page.locator('dialog')).toContainText('were downloaded')
  await press(page, 'Clear')
  await press(page, 'Clear this browser')
  for (const p of [page, other]) await expect(p.locator('#gate h1')).toHaveText('Welcome to Bulletproof')
  await page.waitForTimeout(500)
  const now = await left(page)
  expect(now.filter(k => old.includes(k) && !/\.(outlines|open|steps\.name)$/.test(k))).toEqual([])
  expect(JSON.stringify(now)).not.toContain('tokens')
  expect(drive.folders.length).toBe(2)
  // It comes back from Google Drive.
  await connect(page)
  await shows(page, ['home'])
})

test('clearing Google Drive too shows what goes, and other devices keep theirs', async ({ browser }) => {
  const two = await device(browser)
  const one = await withTwo(browser)
  await connect(two)
  await shows(two, ['home'])
  await one.evaluate(() => { const t = JSON.parse(localStorage.getItem('bulletproof.tokens')); delete t['someone@example.com']; localStorage.setItem('bulletproof.tokens', JSON.stringify(t)); window.chosen = undefined })
  await clear(one)
  await one.getByText('In this browser and in Google Drive').click()
  await press(one, 'Clear')
  await expect(one.locator('dialog')).toContainText('access to the Google Drive of someone@example.com')
  await press(one, 'Continue')
  await expect(one.locator('dialog li')).toHaveText(['Bulletproof (someone@example.com)', 'Bulletproof – Work (other@example.com)'])
  // If it fails, everything is still there.
  drive.broken = (q, act, fail, route) => q.method() === 'PATCH' ? route.abort() : 'go on'
  await press(one, 'Delete everything')
  await expect(one.locator('.notice')).toContainText('this browser still has everything')
  await shows(one, ['job é'])
  drive.broken = null
  await clear(one)
  await one.getByText('In this browser and in Google Drive').click()
  await press(one, 'Clear')
  await press(one, 'Delete everything')
  await expect(one.locator('#gate h1')).toHaveText('Welcome to Bulletproof')
  expect(drive.folders).toEqual([])
  await connect(one)
  await write(one, 'new')
  await expect.poll(() => written(drive, 'Bulletproof'), { timeout: 10000 }).toContain('new')

  await saveNow(two)
  await expect(two.locator('.notice')).toContainText('was deleted from Google Drive')
  await shows(two, ['home'])
  expect(written(drive, 'Bulletproof')).toEqual(['new'])
  await two.getByRole('button', { name: 'Delete it here too' }).click()
  await press(two, 'Delete')
  // It starts again, or shows the new outline if it has found that already. A
  // locator waits while the page is loaded again.
  await expect(two.locator('#gate h1').or(row(two, 'new'))).toBeVisible({ timeout: 10000 })
  await expect(row(two, 'home')).toHaveCount(0)
})

test('clearing warns about what is nowhere else', async ({ browser }) => {
  const page = await device(browser)
  await had(page, 'a')
  await clear(page)
  await expect(page.locator('dialog .warning')).toContainText('“My outline”')
  await expect(page.getByText('In this browser and in Google Drive')).toHaveCount(0)
  const file = page.waitForEvent('download')
  await press(page, 'Download everything')
  expect((await file).suggestedFilename()).toBe('My outline.opml')
  await expect(page.locator('dialog .warning')).toHaveCount(0)
  await press(page, 'Cancel')
  await shows(page, ['a'])
  await clear(page)
  await press(page, 'Clear')
  await expect(page.locator('dialog')).toContainText('nowhere else')
  await press(page, 'Clear this browser')
  await expect(page.locator('#gate h1')).toHaveText('Welcome to Bulletproof')
  await page.reload()
  await shows(page, [''])
})

// ----- The cloud -----

const mark = (page, want) => expect(page.locator('#drive')).toHaveAttribute('data-mark', want, { timeout: 10000 })

test('the cloud shows a check mark only when everything is there', async ({ browser }) => {
  const one = await device(browser)
  await connect(one)
  await write(one, 'a')
  // At once, and not after the change is stored or sent.
  expect(await one.locator('#drive').getAttribute('data-mark')).toBe('dots')
  await expect(one.locator('#drive')).toHaveAttribute('aria-label', /waiting to be saved/)
  await expect(one.locator('#drive .unsent')).toHaveCSS('display', 'inline')
  await expect(one.locator('#drive .unsent')).toHaveCSS('opacity', '1')
  await expect(one.locator('#drive .check')).toHaveCSS('display', 'none')
  await mark(one, 'check')
  expect(written(drive, 'Bulletproof')).toEqual(['a'])

  // Moving the cursor and what comes from another device are no new changes.
  const two = await device(browser)
  await connect(two)
  await shows(two, ['a'])
  await mark(two, 'check')
  await two.evaluate(() => {
    window.marks = []
    new MutationObserver(() => marks.push(document.getElementById('drive').dataset.mark)).observe(document.getElementById('drive'), { attributeFilter: ['data-mark'] })
  })
  await row(two, 'a').click()
  await two.keyboard.press('Home')
  await type(one, 'a', 'b')
  await mark(one, 'dots')
  await mark(one, 'check')
  await saveNow(two)
  await shows(two, ['ab'])
  await two.waitForTimeout(500)
  expect((await two.evaluate(() => marks)).filter(m => m !== 'check')).toEqual([])

  // Another tab shows the same.
  const other = wait(await one.context().newPage())
  await other.goto('/')
  await mark(other, 'check')
  await type(other, 'ab', 'c')
  await mark(other, 'dots')
  await mark(one, 'dots')
  await mark(other, 'check')
  await mark(one, 'check')
  expect(written(drive, 'Bulletproof')).toContain('abc')
})

test('the cloud tells no connection, no approval and waiting changes apart', async ({ browser }) => {
  const page = await device(browser)
  await connect(page)
  await write(page, 'a')
  await mark(page, 'check')
  drive.broken = (q, act, fail, route) => route.abort()
  await saveNow(page)
  await mark(page, 'away')
  await type(page, 'a', 'b')
  await mark(page, 'dots')
  await page.waitForTimeout(5000)
  await mark(page, 'dots')
  await expect(page.locator('#drive')).toHaveText('Offline')
  await expect(page.locator('#drive')).toHaveAttribute('title', /cannot be reached.*wait/)
  // They still wait after a reload, even if the note about it got lost.
  await page.evaluate(() => { const s = JSON.parse(localStorage.getItem('bulletproof.sync')); localStorage.setItem('bulletproof.sync', JSON.stringify({ state: 'saved', at: s.at, up: s.up, waiting: false })) })
  await page.evaluate(() => localStorage.removeItem('bulletproof.tokens'))
  await page.reload()
  await mark(page, 'dots')
  await expect(page.locator('#drive')).toHaveText('Reconnect')
  drive.broken = null
  await page.locator('#drive').click()
  await mark(page, 'check')
  await page.evaluate(() => localStorage.removeItem('bulletproof.tokens'))
  await page.reload()
  await mark(page, 'alert')
  await expect(page.locator('#drive')).toHaveAttribute('title', /approval again.*no new changes/)
})

test('a banner reminds to reconnect when the approval has ended', async ({ browser }) => {
  const page = await device(browser), banner = page.locator('.notice')
  await connect(page)
  await write(page, 'a')
  await mark(page, 'check')
  await expect(banner).toHaveCount(0)
  await page.evaluate(() => localStorage.removeItem('bulletproof.tokens'))
  await page.reload()
  await expect(banner).toContainText('stays in this browser until you reconnect. Allow pop-ups')
  await type(page, 'a', 'b')
  await expect(banner).toContainText('new changes are only in this browser')
  await banner.getByRole('button', { name: 'Later' }).click()
  await page.reload()
  await expect(page.locator('#drive')).toHaveText('Reconnect')
  await expect(banner).toHaveCount(0)
  await page.evaluate(() => localStorage.setItem('bulletproof.later', Date.now() - 1))
  await page.reload()
  await banner.getByRole('button', { name: 'Reconnect' }).click()
  await mark(page, 'check')
  await expect(banner).toHaveCount(0)
})

test('where pop-ups are allowed, opening the page reconnects', async ({ browser }) => {
  const page = await device(browser)
  await connect(page)
  await write(page, 'a')
  await mark(page, 'check')
  await page.evaluate(() => { localStorage.removeItem('bulletproof.tokens'); localStorage.setItem('test.popups', '1') })
  await page.reload()
  await mark(page, 'check')
  await expect(page.locator('#drivetext')).toHaveText('')
  await expect(page.locator('.notice')).toHaveCount(0)
  expect(await page.evaluate(() => [asked.login_hint, asked.prompt])).toEqual(['someone@example.com', ''])
})

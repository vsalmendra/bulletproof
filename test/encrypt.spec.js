// Encrypted outlines, with a Google Drive that only exists here.
import { test, expect, wait } from './page.js'
import { makeDrive } from './drive.js'

const PASSWORD = 'lantern bicycle orchard', NEXT = 'velvet harbour thirteen'
const texts = page => page.$$eval('#outline .row .text', all => all.map(t => t.textContent))
const shows = (page, want) => expect.poll(() => texts(page), { timeout: 15000 }).toEqual(want)
const press = (page, name) => page.getByRole('button', { name, exact: true }).click()
const menu = async (page, name) => { await page.locator('#more').click(); await page.getByRole('menuitem', { name }).click() }
const saved = page => expect(page.locator('#drive')).toHaveAttribute('data-mark', 'check', { timeout: 15000 })
const saveNow = async page => { await page.locator('#drive').click(); await press(page, 'Save now') }

let drive, devices
test.beforeEach(({}) => { drive = makeDrive(); devices = [] })
/** Every device has one outline in its list: the old folder is not another one. */
const single = async () => {
  for (const c of devices) for (const page of c.pages()) {
    expect(await page.evaluate(() => JSON.parse(localStorage.getItem('bulletproof.outlines')).length)).toBe(1)
  }
}
test.afterEach(async () => { await single(); for (const c of devices) await c.close() })

async function device(browser, offer = true) {
  const context = await browser.newContext()
  devices.push(context)
  if (offer) await context.addInitScript(() => { if (location.hostname === 'localhost') localStorage.setItem('bulletproof.try', 'encryption') })
  await drive.attach(context)
  const page = wait(await context.newPage())
  page.on('pageerror', e => { throw e })
  await page.goto('/')
  return page
}
async function connect(page) {
  await press(page, 'Connect Google Drive')
  await expect(page.locator('#drive')).toBeVisible()
}
async function type(page, at, more) {
  await page.locator('#outline .text').getByText(at, { exact: true }).click()
  await page.keyboard.press('End')
  await page.keyboard.type(more)
}
/** Turns encryption on up to the last step, and gives the recovery code. */
async function prepare(page) {
  await menu(page, 'Encrypt this outline…')
  await press(page, 'Go on')
  await page.getByLabel('New password').fill(PASSWORD)
  await page.getByLabel('The same again').fill(PASSWORD)
  await press(page, 'Go on')
  await expect(page.getByRole('button', { name: 'Encrypt now' })).toBeDisabled()
  const code = await page.locator('dialog .code').textContent()
  await page.getByLabel('I have saved the code').check()
  return code
}
async function encrypt(page) {
  const code = await prepare(page)
  await press(page, 'Encrypt now')
  await expect(page.getByRole('heading', { name: 'This outline is encrypted' })).toBeVisible({ timeout: 20000 })
  await press(page, 'Close')
  return code
}
async function unlock(page, secret) {
  await page.getByLabel('Password or recovery code').fill(secret)
  await press(page, 'Unlock')
}
/** An outline with "secret one" and "secret two" that is on Google Drive. */
async function begin(browser) {
  const page = await device(browser)
  await connect(page)
  await page.keyboard.type('secret one')
  await page.keyboard.press('Enter')
  await page.keyboard.type('secret two')
  await saved(page)
  return page
}
/** Everything that the browser stores, as one text. */
const everything = page => page.evaluate(async () => {
  const done = r => new Promise((yes, no) => { r.onsuccess = () => yes(r.result); r.onerror = () => no(r.error) })
  const all = [JSON.stringify(localStorage), JSON.stringify(sessionStorage)]
  for (const { name } of await indexedDB.databases()) {
    const db = await done(indexedDB.open(name))
    for (const s of db.objectStoreNames) all.push(JSON.stringify(await done(db.transaction(s).objectStore(s).getAll())))
    db.close()
  }
  return all.join('\n')
})
const onDrive = () => JSON.stringify([...drive.files.values()])

test('encryption is not offered yet', async ({ browser }) => {
  const page = await device(browser, false)
  await connect(page)
  await page.locator('#more').click()
  await expect(page.getByRole('menuitem', { name: 'Download backup' })).toBeVisible()
  await expect(page.getByRole('menuitem', { name: /crypt/ })).toHaveCount(0)
})

test('nothing readable is left, and the password opens it', async ({ browser }) => {
  const page = await begin(browser)
  expect(await everything(page)).toContain('secret one')
  expect(onDrive()).toContain('secret one')
  const old = drive.folder.id
  const code = await encrypt(page)
  await shows(page, ['secret one', 'secret two'])
  await type(page, 'secret two', ' and more')
  await saved(page)
  await expect.poll(onDrive).not.toContain('secret')
  await expect.poll(() => drive.files.get(old).trashed).toBe(true)
  expect(drive.folders.map(f => f.appProperties.bulletproof)).toEqual(['sealed'])
  await expect.poll(() => everything(page)).not.toContain('secret')

  // Loading the page again does not ask, and the undo history is still there.
  await page.reload()
  await shows(page, ['secret one', 'secret two and more'])
  await page.locator('#outline .text').first().click()
  await page.keyboard.press('Control+Z')
  await shows(page, ['secret one', 'secret two'])
  // What was typed just before is noted, and not readable.
  await type(page, 'secret two', '!')
  await page.goto('/LICENSE.txt')
  expect(await everything(page)).not.toContain('secret')
  // Nor does another tab that opens while one has the key.
  await page.goto('/')
  await shows(page, ['secret one', 'secret two!'])
  const other = wait(await page.context().newPage())
  await other.goto('/')
  await shows(other, ['secret one', 'secret two!'])

  // Locking closes both.
  await menu(page, 'Lock')
  for (const p of [page, other]) {
    await expect(p.getByRole('heading', { name: '“My outline” is locked' })).toBeVisible()
    await expect(p.locator('#bar')).toBeHidden()
    expect(await p.content()).not.toContain('secret')
  }
  await other.close()
  await unlock(page, 'something else')
  await expect(page.getByRole('alert')).toContainText('not the password')
  await unlock(page, code)
  await shows(page, ['secret one', 'secret two!'])
  await saved(page)
})

test('a page that is opened anew asks for the password', async ({ browser }) => {
  const page = await begin(browser)
  await encrypt(page)
  await saved(page)
  const context = page.context()
  await page.close()
  const next = await context.newPage()
  await next.goto('/')
  await expect(next.getByRole('heading', { name: '“My outline” is locked' })).toBeVisible()
  await unlock(next, PASSWORD)
  await shows(next, ['secret one', 'secret two'])
})

test('another device with changes of its own', async ({ browser }) => {
  const one = await begin(browser), two = await device(browser)
  await connect(two)
  await shows(two, ['secret one', 'secret two'])
  // It writes without a connection while the first one encrypts the outline.
  await two.context().setOffline(true)
  drive.broken = (q, act, fail, route, context) => context === two.context() ? route.abort() : 'go on'
  await type(two, 'secret one', ' from two')
  await two.waitForTimeout(500)
  await encrypt(one)
  await type(one, 'secret two', ' from one')
  await saved(one)
  drive.broken = null
  await two.context().setOffline(false)
  await saveNow(two)
  await press(two, 'Unlock')
  await unlock(two, PASSWORD)
  await shows(two, ['secret one from two', 'secret two from one'])
  await saved(two)
  await saveNow(one)
  await shows(one, ['secret one from two', 'secret two from one'])
  expect(onDrive()).not.toContain('secret')
  expect(await everything(two)).not.toContain('secret')
  expect(drive.folders.length).toBe(1)

  // A new device.
  const three = await device(browser)
  await connect(three)
  await press(three, 'Unlock')
  await unlock(three, PASSWORD)
  await shows(three, ['secret one from two', 'secret two from one'])
})

test('another device that writes at the same moment', async ({ browser }) => {
  const one = await begin(browser), two = await device(browser)
  await connect(two)
  await shows(two, ['secret one', 'secret two'])
  await prepare(one)
  // Its change takes the number that would have closed the folder.
  let copies = 0
  drive.broken = async (q, act, fail, route, context) => {
    if (context === one.context() && q.method() === 'POST' && q.url().includes('/upload') && !copies && (q.postData() ?? '').includes('"moved"')) {
      copies++
      await type(two, 'secret two', ' in time')
      await saveNow(two)
      await saved(two)
    }
    return 'go on'
  }
  await press(one, 'Encrypt now')
  await expect(one.getByRole('heading', { name: 'This outline is encrypted' })).toBeVisible({ timeout: 30000 })
  await press(one, 'Close')
  expect(copies).toBe(1)
  await shows(one, ['secret one', 'secret two in time'])
  await saveNow(two)
  await press(two, 'Unlock')
  await unlock(two, PASSWORD)
  await shows(two, ['secret one', 'secret two in time'])
  await saved(two)
  await expect.poll(onDrive).not.toContain('secret')
})

for (const [when, what] of [['before the folder is closed', '"moved"'], ['after it', '"trashed":true']]) {
  test(`stopping halfway, ${when}`, async ({ browser }) => {
    const page = await begin(browser)
    await prepare(page)
    let stopped = false
    drive.broken = (q, act, fail, route) => {
      stopped ||= q.method() !== 'GET' && (q.postData() ?? '').includes(what)
      return stopped ? route.abort() : 'go on'
    }
    await press(page, 'Encrypt now')
    await expect.poll(() => stopped, { timeout: 20000 }).toBe(true)
    const context = page.context()
    await page.waitForTimeout(500)
    await page.close()
    drive.broken = null
    const next = await context.newPage()
    await next.goto('/')
    if (what === '"moved"') {
      await shows(next, ['secret one', 'secret two'])
      await type(next, 'secret two', '!')
      await saveNow(next)
      await saved(next)
      // It is what it was, and the draft is gone.
      await expect.poll(() => [...drive.files.values()].filter(f => f.mimeType.endsWith('folder')).map(f => f.appProperties.bulletproof)).toEqual(['outline'])
    } else {
      await unlock(next, PASSWORD)
      await shows(next, ['secret one', 'secret two'])
      await saveNow(next)
      await saved(next)
      await expect.poll(onDrive).not.toContain('secret')
    }
  })
}

test('changing the password, and turning encryption off', async ({ browser }) => {
  const page = await begin(browser)
  const code = await encrypt(page)
  await saved(page)
  await menu(page, 'Change password…')
  await page.getByLabel('Password or recovery code').fill(code)
  await press(page, 'Go on')
  await page.getByLabel('New password').fill(NEXT)
  await page.getByLabel('The same again').fill(NEXT)
  await press(page, 'Change')
  await expect(page.getByRole('heading', { name: 'The password is changed' })).toBeVisible({ timeout: 15000 })
  await press(page, 'Close')
  expect(drive.all.filter(f => f.name.startsWith('keys')).map(f => f.name)).toEqual(['keys 2.json'])
  await menu(page, 'Lock')
  await unlock(page, PASSWORD)
  await expect(page.getByRole('alert')).toContainText('not the password')
  await unlock(page, NEXT)
  await shows(page, ['secret one', 'secret two'])

  const two = await device(browser)
  await connect(two)
  await press(two, 'Unlock')
  await unlock(two, NEXT)
  await shows(two, ['secret one', 'secret two'])
  await saved(two)

  await menu(page, 'Turn off encryption…')
  await page.getByLabel('Password or recovery code').fill(NEXT)
  await press(page, 'Turn off')
  await expect(page.locator('dialog')).toBeHidden({ timeout: 20000 })
  await saved(page)
  expect(onDrive()).toContain('secret one')
  expect(await everything(page)).toContain('secret one')
  // The other device does not take the word of Google Drive for it.
  await type(two, 'secret two', '?')
  await saveNow(two)
  await press(two, 'Look at this')
  expect(onDrive()).not.toContain('two?')
  await two.getByLabel('Password or recovery code').fill(NEXT)
  await press(two, 'Go on')
  await saved(two)
  await saveNow(page)
  await shows(page, ['secret one', 'secret two?'])
})

// Encrypted outlines, with a Google Drive that only exists here.
import { readFile } from 'node:fs/promises'
import { test, expect, wait } from './page.js'
import { makeDrive } from './drive.js'

const PASSWORD = 'lantern bicycle orchard', NEXT = 'velvet harbour thirteen'
const texts = page => page.$$eval('#outline .row .text', all => all.map(t => t.textContent))
const shows = (page, want) => expect.poll(() => texts(page), { timeout: 15000 }).toEqual(want)
const press = (page, name) => page.getByRole('button', { name, exact: true }).click()
const menu = async (page, name) => { await page.locator('#more').click(); await page.getByRole('menuitem', { name }).click() }
const saved = page => expect(page.locator('#drive')).toHaveAttribute('data-mark', 'check', { timeout: 15000 })
const saveNow = async page => { await page.locator('#drive').click(); await press(page, 'Save now') }

let drive, devices, outlinesHere
test.beforeEach(({}) => { drive = makeDrive(); devices = []; outlinesHere = 1 })
/** Every device has one outline in its list, if the test made no other: the old
    folder is not another one. */
const single = async () => {
  for (const c of devices) for (const page of c.pages()) {
    expect(await page.evaluate(() => JSON.parse(localStorage.getItem('bulletproof.outlines')).length)).toBe(outlinesHere)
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
  await menu(page, /^Lock$/)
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

test('the page at the side has the key of the one next to it', async ({ browser }) => {
  const page = await begin(browser)
  await encrypt(page)
  await page.setViewportSize({ width: 1200, height: 700 })
  await menu(page, 'Side by side')
  const side = page.frameLocator('#side'), first = side.locator('#outline .text').first()
  await expect(first).toHaveText('secret one')
  await page.reload()
  await expect(first).toHaveText('secret one')
  await side.locator('#unside').click()
  await expect(page.locator('#side')).toHaveCount(0)
  expect(await page.evaluate(() => sessionStorage.getItem('bulletproof.keys'))).toBeNull()
  await menu(page, 'Side by side')
  await expect(first).toHaveText('secret one')
  await menu(page, /^Lock$/)
  await isLocked(page)
  await expect(page.locator('#side')).toBeHidden()
  await unlock(page, PASSWORD)
  await expect(first).toHaveText('secret one')
})

test('the outline locks by itself', async ({ browser }) => {
  test.slow()
  const page = await begin(browser)
  await encrypt(page)
  await saved(page)
  await menu(page, 'Lock by itself…')
  await page.getByLabel('Lock when it is not used').selectOption('After 1 minute')
  await press(page, 'Save')
  const rule = () => page.evaluate(() => JSON.parse(localStorage.getItem('bulletproof.lock')))
  expect(await rule()).toEqual({ after: 60000, leaving: false })
  // A stricter rule is saved at once, and a looser one asks first.
  await menu(page, 'Lock by itself…')
  await page.getByLabel('Also when I go').check()
  await press(page, 'Save')
  expect(await rule()).toEqual({ after: 60000, leaving: true })
  await menu(page, 'Lock by itself…')
  await page.getByLabel('Also when I go').uncheck()
  await press(page, 'Save')
  expect(await rule()).toEqual({ after: 60000, leaving: true })
  await page.getByLabel('Password or recovery code').fill(PASSWORD)
  await press(page, 'Save')
  await expect(page.locator('dialog')).toBeHidden({ timeout: 15000 })
  expect(await rule()).toEqual({ after: 60000, leaving: false })
  const set = r => page.evaluate(r => localStorage.setItem('bulletproof.lock', JSON.stringify(r)), r)
  // While a session runs, it stays open.
  await page.locator('#clock').click()
  await press(page, 'Start session')
  await set({ after: 2000, leaving: false })
  await page.waitForTimeout(3500)
  await expect(page.locator('#outline')).toContainText('secret one')
  await press(page, 'End session')
  await press(page, 'End it?')
  await isLocked(page)
  await unlock(page, PASSWORD)
  await expect(page.locator('#outline')).toContainText('secret one')
  // Another tab that is used keeps both open.
  const other = wait(await page.context().newPage())
  await set({ after: 0, leaving: true })
  await other.goto('/')
  const leave = away => page.evaluate(away => {
    Object.defineProperty(document, 'hidden', { configurable: true, get: () => away })
    document.dispatchEvent(new Event('visibilitychange'))
  }, away)
  await leave(true)
  await other.evaluate(() => document.dispatchEvent(new Event('visibilitychange')))
  await page.waitForTimeout(3000)
  await expect(page.locator('#outline')).toContainText('secret one')
  await leave(false)
  await leave(true)
  await isLocked(page)
  await isLocked(other)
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
  await menu(page, /^Lock$/)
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

  // An old list of passwords that is put back is replaced.
  const list = drive.all.find(f => f.name.startsWith('keys')), now = structuredClone(list)
  list.name = 'keys 1.json'
  list.content.about.n = 1
  await page.reload()
  await expect.poll(() => drive.all.filter(f => f.name.startsWith('keys')).map(f => [f.name, f.content])).toEqual([[now.name, now.content]])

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

// ----- Encrypted backups -----

const fileOf = async (page, name) => {
  const wait = page.waitForEvent('download')
  await press(page, name)
  const file = await wait
  return { name: file.suggestedFilename(), text: await readFile(await file.path(), 'utf8') }
}
const restoreFrom = (page, text, name = 'backup.json') => page.locator('#file').setInputFiles({ name, mimeType: 'application/json', buffer: Buffer.from(text) })

test('an encrypted backup opens with the password or the code of its day', async ({ browser }) => {
  const page = await begin(browser), code = await encrypt(page)
  await saved(page)
  await menu(page, 'Download backup')
  const file = await fileOf(page, 'Encrypted')
  expect(file.name).toMatch(/^bulletproof-[\d-]+ \(encrypted\)\.json$/)
  expect(file.text).not.toContain('secret')
  await menu(page, 'Download backup')
  await press(page, 'Readable')
  await page.getByLabel('Password or recovery code').fill('not the password')
  await press(page, 'Go on')
  await expect(page.getByRole('alert')).toContainText('This is not the password')
  await page.getByLabel('Password or recovery code').fill(PASSWORD)
  expect((await fileOf(page, 'Go on')).text).toContain('secret one')
  await menu(page, 'Download as Markdown')
  await press(page, 'Download')
  await page.getByLabel('Password or recovery code').fill(PASSWORD)
  expect((await fileOf(page, 'Go on')).text).toContain('secret one')

  await menu(page, 'Change password…')
  await page.getByLabel('Password or recovery code').fill(PASSWORD)
  await press(page, 'Go on')
  await page.getByLabel('New password').fill(NEXT)
  await page.getByLabel('The same again').fill(NEXT)
  await press(page, 'Change')
  await expect(page.locator('dialog')).toContainText('still open with the old one', { timeout: 15000 })
  await press(page, 'Close')
  await type(page, 'secret two', ' and more')
  const now = ['secret one', 'secret two and more']

  // The new password is not the one of the file, and a changed file opens with none.
  await restoreFrom(page, file.text)
  await page.getByLabel('Password or recovery code').fill(NEXT)
  await press(page, 'Open')
  await expect(page.getByRole('alert')).toContainText('from when the backup was made')
  await press(page, 'Cancel')
  const { box, ...rest } = JSON.parse(file.text)
  await restoreFrom(page, JSON.stringify({ ...rest, box: box.slice(0, 60) + (box[60] === 'A' ? 'B' : 'A') + box.slice(61) }))
  await page.getByLabel('Password or recovery code').fill(PASSWORD)
  await press(page, 'Open')
  await expect(page.getByRole('alert')).toContainText('damaged')
  await press(page, 'Cancel')
  await shows(page, now)

  await restoreFrom(page, file.text)
  await page.getByLabel('Password or recovery code').fill(PASSWORD)
  await press(page, 'Open')
  await expect(page.locator('dialog')).not.toContainText('readable form')
  await press(page, 'Restore')
  await shows(page, ['secret one', 'secret two'])

  // An outline without encryption, in another account.
  drive = makeDrive()
  const two = await device(browser, false)
  await connect(two)
  await restoreFrom(two, file.text)
  await two.getByLabel('Password or recovery code').fill(code)
  await press(two, 'Open')
  await expect(two.locator('dialog')).toContainText('stored in readable form')
  await press(two, 'Restore')
  await shows(two, ['secret one', 'secret two'])
})

test('the name of an outline is hidden from Google Drive', async ({ browser }) => {
  test.slow()
  const page = await begin(browser), two = await device(browser)
  await encrypt(page)
  await saved(page)
  const folder = () => drive.folders.map(f => f.name)
  const rename = async name => {
    await page.locator('#crumbs .which').click()
    await page.getByRole('menuitem', { name: 'Rename…' }).click()
    await page.getByLabel('Name').fill(name)
    await press(page, 'Rename')
  }
  await rename('Divorce')
  await expect.poll(folder).toEqual(['Bulletproof – Divorce'])
  await menu(page, 'Hide the name on Google Drive')
  await expect(page.getByRole('heading', { name: 'The name is hidden' })).toBeVisible({ timeout: 15000 })
  await press(page, 'Close')
  expect(folder()[0]).toMatch(/^Bulletproof – Encrypted .{4}$/)
  await rename('Lawyer')
  await saved(page)
  expect(folder()[0]).toMatch(/^Bulletproof – Encrypted .{4}$/)
  await expect.poll(() => drive.all.filter(f => f.name.startsWith('keys')).length).toBe(1)
  expect(onDrive()).not.toMatch(/Divorce|Lawyer/)
  await expect(page.locator('#crumbs .which')).toHaveText('Lawyer')
  // A new device shows the neutral name until it is unlocked.
  await connect(two)
  await press(two, 'Unlock')
  await unlock(two, PASSWORD)
  await shows(two, ['secret one', 'secret two'])
  await saved(two)
  await expect(two.locator('#crumbs .which')).toHaveText('Lawyer', { timeout: 15000 })
  await menu(page, 'Hide the name on Google Drive')
  await expect.poll(folder, { timeout: 15000 }).toEqual(['Bulletproof – Lawyer'])
})

test('all outlines at once, encrypted', async ({ browser }) => {
  const page = await begin(browser)
  await encrypt(page)
  await saved(page)
  outlinesHere = 2
  await page.evaluate(async () => {
    const { newOutline } = await import('/sync.js'), { outlines } = await import('/outlines.js')
    outlines.open(await newOutline('Plain', 'someone@example.com'))
  })
  await page.reload()
  await page.locator('#outline .text').first().click()
  await page.keyboard.type('open words')
  await saved(page)
  await menu(page, 'Download all outlines')
  await expect(page.locator('dialog')).toContainText('“Plain” is not encrypted, and stays readable.')
  const { name, text } = await fileOf(page, 'Encrypted')
  expect(name).toMatch(/\.zip$/)
  for (const s of ['My outline (encrypted).json', 'Plain.opml', 'open words']) expect(text).toContain(s)
  expect(text).not.toContain('secret one')
  // In readable form, each encrypted one is asked for.
  await menu(page, 'Download all outlines')
  await press(page, 'Readable')
  await expect(page.locator('dialog')).toContainText('everything in “My outline”')
  await page.getByLabel('Password or recovery code').fill(PASSWORD)
  expect((await fileOf(page, 'Go on')).text).toContain('secret one')
  // An outline that is locked cannot be in it, and the app says so.
  const context = page.context()
  await page.close()
  const next = await context.newPage()
  await next.goto('/')
  await shows(next, ['open words'])
  await menu(next, 'Download all outlines')
  expect((await fileOf(next, 'Encrypted')).name).toBe('Plain.opml')
  await expect(next.locator('#notices')).toContainText('“My outline” is locked, so the download is not complete.')
})

// ----- Passkeys, from the simulated device of Chrome -----

/** Gives the page a device that can have passkeys. `can` tells whether they give
    a secret. */
async function touch(page, can = true) {
  const cdp = await page.context().newCDPSession(page)
  await cdp.send('WebAuthn.enable')
  const { authenticatorId } = await cdp.send('WebAuthn.addVirtualAuthenticator', { options: {
    protocol: 'ctap2', ctap2Version: 'ctap2_1', transport: 'internal', hasResidentKey: true, hasUserVerification: true, hasPrf: can, isUserVerified: true, automaticPresenceSimulation: true,
  } })
  return {
    count: async () => (await cdp.send('WebAuthn.getCredentials', { authenticatorId })).credentials.length,
    /** Whether the finger is the right one. */
    verify: isUserVerified => cdp.send('WebAuthn.setUserVerified', { authenticatorId, isUserVerified }),
  }
}
const isLocked = (page, name = 'My outline') => expect(page.getByRole('heading', { name: `“${name}” is locked` })).toBeVisible()
async function addPasskey(page) {
  await press(page, 'Make a passkey')
  await press(page, 'Try the passkey')
  await expect(page.getByRole('heading', { name: 'The passkey works' })).toBeVisible({ timeout: 15000 })
  await press(page, 'Close')
}
/** Encrypts the outline and adds a passkey, as the app offers it. */
async function withPasskey(browser) {
  const page = await begin(browser), finger = await touch(page)
  const code = await prepare(page)
  await press(page, 'Encrypt now')
  await expect(page.getByRole('heading', { name: 'This outline is encrypted' })).toBeVisible({ timeout: 20000 })
  await press(page, 'Use a passkey next time')
  await addPasskey(page)
  await saved(page)
  return { page, finger, code }
}

test('a passkey opens the outline, also without a connection', async ({ browser }) => {
  const { page, finger } = await withPasskey(browser)
  expect(await finger.count()).toBe(1)
  expect(drive.all.filter(f => f.name.startsWith('keys')).map(f => f.name)).toEqual(['keys 2.json'])
  await menu(page, /^Lock$/)
  await isLocked(page)
  await expect(page.getByLabel('Password or recovery code')).toBeHidden()

  drive.broken = (q, act, fail, route) => route.abort()
  await press(page, 'Unlock with a passkey')
  await shows(page, ['secret one', 'secret two'])
  drive.broken = null
  await saveNow(page)
  await saved(page)

  // The wrong finger, and then the password.
  await menu(page, /^Lock$/)
  await isLocked(page)
  await finger.verify(false)
  await press(page, 'Unlock with a passkey')
  await expect(page.getByRole('alert')).toContainText('No passkey was used')
  await unlock(page, PASSWORD)
  await shows(page, ['secret one', 'secret two'])
  await saved(page)
  await expect(page.locator('#notices')).not.toContainText('next time')
})

test('a browser that has nothing of the outline opens it with a passkey', async ({ browser }) => {
  const { page } = await withPasskey(browser)
  await page.goto('/LICENSE.txt')
  await page.evaluate(async () => {
    localStorage.clear()
    sessionStorage.clear()
    for (const { name } of await indexedDB.databases()) await new Promise(yes => { const r = indexedDB.deleteDatabase(name); r.onsuccess = r.onerror = yes })
  })
  await page.goto('/')
  await connect(page)
  await press(page, 'Unlock')
  await press(page, 'Unlock with a passkey')
  await shows(page, ['secret one', 'secret two'])
  await saved(page)
  expect(onDrive()).not.toContain('secret')
})

test('one touch opens two outlines', async ({ browser }) => {
  const { page, finger } = await withPasskey(browser)
  await page.evaluate(async () => {
    const { newOutline } = await import('/sync.js'), { outlines } = await import('/outlines.js')
    outlines.open(await newOutline('Second', 'someone@example.com'))
  })
  await page.reload()
  await expect(page.locator('#crumbs')).toContainText('Second')
  await page.keyboard.type('secret three')
  await saved(page)
  await prepare(page)
  await press(page, 'Encrypt now')
  await press(page, 'Use a passkey next time')
  await press(page, 'Use one that I have')
  await expect(page.getByRole('heading', { name: 'The passkey works' })).toBeVisible({ timeout: 15000 })
  await press(page, 'Close')
  expect(await finger.count()).toBe(1)
  await saved(page)
  await menu(page, /^Lock$/)
  await isLocked(page, 'Second')
  await press(page, 'Unlock with a passkey')
  await shows(page, ['secret three'])
  await page.evaluate(async () => (await import('/outlines.js')).outlines.open((await import('/outlines.js')).outlines.all[0].id))
  await page.reload()
  await shows(page, ['secret one', 'secret two'])
  outlinesHere = 2
})

test('a passkey that gives no secret is not used', async ({ browser }) => {
  const page = await begin(browser)
  await touch(page, false)
  await encrypt(page)
  await saved(page)
  await menu(page, 'Passkeys…')
  await page.getByLabel('Password or recovery code').fill(PASSWORD)
  await press(page, 'Go on')
  await press(page, 'Make a passkey')
  await press(page, 'Try the passkey')
  await expect(page.locator('dialog')).toContainText('cannot open an outline')
  await expect(page.locator('dialog')).toContainText('Google Password Manager')
  await expect(page.locator('dialog')).toContainText('Details: it gave no secret')
  await press(page, 'Close')
  expect(drive.all.filter(f => f.name.startsWith('keys')).map(f => f.name)).toEqual(['keys 1.json'])
  await menu(page, /^Lock$/)
  await unlock(page, PASSWORD)
  await shows(page, ['secret one', 'secret two'])
  // Typing the password offers a passkey.
  await saved(page)
  await expect(page.locator('#notices')).toContainText('next time?')
  await press(page, 'Not now')
  await expect(page.locator('#notices')).not.toContainText('next time?')
})

test('a passkey sets a new password, and can be removed', async ({ browser }) => {
  const { page, code } = await withPasskey(browser)
  await menu(page, 'Change password…')
  await press(page, 'Go on with a passkey')
  await page.getByLabel('New password').fill(NEXT)
  await page.getByLabel('The same again').fill(NEXT)
  await press(page, 'Change')
  await expect(page.getByRole('heading', { name: 'The password is changed' })).toBeVisible({ timeout: 15000 })
  await press(page, 'Close')
  await menu(page, /^Lock$/)
  await press(page, 'Unlock with a passkey')
  await shows(page, ['secret one', 'secret two'])
  await saved(page)

  await menu(page, 'Download backup')
  await press(page, 'Readable')
  expect((await fileOf(page, 'Go on with a passkey')).text).toContain('secret one')
  await menu(page, 'Passkeys…')
  await page.getByRole('button', { name: /^Remove: Added on/ }).click()
  await press(page, 'Remove')
  await press(page, 'Remove with a passkey')
  await expect(page.getByRole('heading', { name: 'The passkey is removed' })).toBeVisible({ timeout: 15000 })
  await press(page, 'Close')
  await menu(page, /^Lock$/)
  await isLocked(page)
  await expect(page.getByRole('button', { name: 'Unlock with a passkey' })).toHaveCount(0)
  await unlock(page, NEXT)
  await shows(page, ['secret one', 'secret two'])
  await menu(page, /^Lock$/)
  await unlock(page, code)
  await shows(page, ['secret one', 'secret two'])
})

test('encrypting again with a new key', async ({ browser }) => {
  const { page } = await withPasskey(browser), two = await device(browser)
  await connect(two)
  await press(two, 'Unlock')
  await press(two, 'Use the password')
  await unlock(two, PASSWORD)
  await shows(two, ['secret one', 'secret two'])
  await saved(two)
  await menu(page, 'Passkeys…')
  await page.getByRole('button', { name: /^Remove: / }).click()
  await press(page, 'Encrypt again…')
  await press(page, 'Go on with a passkey')
  await page.getByLabel('New password').fill(NEXT)
  await page.getByLabel('The same again').fill(NEXT)
  await press(page, 'Go on')
  await page.getByLabel('I have saved the code').check()
  await press(page, 'Encrypt now')
  await expect(page.getByRole('heading', { name: 'This outline is encrypted' })).toBeVisible({ timeout: 20000 })
  await press(page, 'Close')
  await type(two, 'secret two', ' from two')
  await saveNow(two)
  await press(two, 'Unlock')
  await expect(two.getByRole('button', { name: 'Unlock with a passkey' })).toHaveCount(0)
  await unlock(two, PASSWORD)
  await expect(two.getByRole('alert')).toContainText('not the password')
  await unlock(two, NEXT)
  await shows(two, ['secret one', 'secret two from two'])
  await saved(two)
  await saveNow(page)
  await shows(page, ['secret one', 'secret two from two'])
  expect(onDrive()).not.toContain('secret')
  expect(drive.folders.length).toBe(1)
})

test('a link offers encryption before it is offered to everyone', async ({ browser }) => {
  const page = await device(browser, false)
  await page.goto('/?try=encryption')
  expect(new URL(page.url()).search).toBe('')
  await connect(page)
  await page.locator('#more').click()
  await expect(page.getByRole('menuitem', { name: 'Encrypt this outline…' })).toBeVisible()
})

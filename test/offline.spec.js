// Installing the app, and the service worker, which the other tests leave out.
import { test as base, expect } from '@playwright/test'
import { createHash } from 'node:crypto'
import { readFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { makeDrive } from './drive.js'
import { connected } from './page.js'

const types = { html: 'text/html', js: 'text/javascript', css: 'text/css', svg: 'image/svg+xml', txt: 'text/plain', json: 'application/json', png: 'image/png', webmanifest: 'application/manifest+json' }

/** A site of its own for each test, in a folder and with a cache of 10 minutes,
    like GitHub Pages. */
const test = base.extend({
  serviceWorkers: 'allow',
  site: async ({}, use) => {
    const changed = {}, site = { down: false, hangs: false, broken: false }
    const get = async name => changed[name] ?? readFile(new URL(`../dist/${name}`, import.meta.url))
    site.release = async (version, files) => {
      const v = JSON.parse(await get('version.json'))
      for (const [name, text] of Object.entries(files)) v.files[name] = createHash('sha256').update(text).digest('hex')
      if (!site.broken) Object.assign(changed, files)
      changed['version.json'] = JSON.stringify({ ...v, version })
    }
    const server = createServer(async (req, res) => {
      if (site.down) return req.socket.destroy()
      if (site.hangs) return
      const path = new URL(req.url, 'http://x').pathname, name = path.slice('/bulletproof/'.length) || 'index.html'
      try {
        if (!path.startsWith('/bulletproof/')) throw new Error('outside')
        const body = await get(name)
        res.writeHead(200, { 'content-type': types[name.split('.').pop()], 'cache-control': 'max-age=600' }).end(body)
      } catch { res.writeHead(404).end() }
    })
    await new Promise(yes => server.listen(0, '127.0.0.1', yes))
    site.url = `http://localhost:${server.address().port}/bulletproof/`
    await use(site)
    server.closeAllConnections()
    server.close()
  },
})

const color = page => page.evaluate(() => getComputedStyle(document.documentElement).getPropertyValue('--test').trim())
const styles = async n => ({ 'style.css': `:root { --test: ${n} }` })
/** Opens the app for the first time, and waits until its files are kept. */
async function open(page, site, before = connected) {
  await before(page.context())
  await page.goto(site.url)
  await page.evaluate(() => navigator.serviceWorker.ready)
  await expect.poll(() => page.evaluate(async () => !!navigator.serviceWorker.controller && !!await caches.match('version.json'))).toBe(true)
}

test('the browser can install it', async ({ page, site }) => {
  await open(page, site)
  const cdp = await page.context().newCDPSession(page)
  const { url, errors, data } = await cdp.send('Page.getAppManifest')
  expect(url).toBe(site.url + 'manifest.webmanifest')
  expect(errors).toEqual([])
  const { installabilityErrors } = await cdp.send('Page.getInstallabilityErrors')
  expect(installabilityErrors.filter(e => e.errorId !== 'in-incognito')).toEqual([])
  for (const { src, sizes } of JSON.parse(data).icons) {
    expect(await page.evaluate(async src => { const i = new Image(); i.src = src; await i.decode(); return `${i.width}x${i.height}` }, src)).toBe(sizes)
  }
})

test('the menu offers to install only when the browser can', async ({ page, site }) => {
  await page.goto(site.url)
  const more = page.getByRole('button', { name: 'Menu', exact: true }), entry = page.getByRole('menuitem', { name: 'Install as an app…' })
  await more.click()
  await expect(page.getByRole('menuitem', { name: 'Download backup' })).toBeVisible()
  await expect(entry).toHaveCount(0)
  await page.keyboard.press('Escape')
  await page.evaluate(() => dispatchEvent(Object.assign(new Event('beforeinstallprompt', { cancelable: true }), { prompt() { window.prompted = true } })))
  await more.click()
  await entry.click()
  expect(await page.evaluate(() => window.prompted)).toBe(true)
  await more.click()
  await expect(entry).toHaveCount(0)
})

test('it opens without a connection, with the outline', async ({ page, context, site }) => {
  await open(page, site)
  await page.locator('#outline .text').first().click()
  await page.keyboard.type('Garden')
  await page.waitForTimeout(1500)
  site.down = true
  await page.close()
  const again = await context.newPage()
  await again.goto(site.url)
  await expect(again.locator('#outline .text')).toHaveText('Garden')
  await again.keyboard.type(' shed')
  await expect(again.locator('#outline .text')).toHaveText('Garden shed')
  await again.goto(site.url + 'privacy.html')
  await expect(again.getByRole('heading', { level: 1 })).toHaveText('Privacy policy')
})

test('a diagram is drawn without a connection, after the first one', async ({ page, context, site }) => {
  await open(page, site)
  await page.locator('#outline .text').first().click()
  await page.keyboard.type('mermaid /code')
  await page.keyboard.press('Enter')
  await page.keyboard.insertText('graph TD\n  A --> B')
  await page.locator('#add').click()
  await expect(page.locator('#outline .shown img')).toBeVisible({ timeout: 15000 })
  await page.waitForTimeout(1500)
  site.down = true
  await page.close()
  const again = await context.newPage()
  await again.goto(site.url)
  await expect(again.locator('#outline .shown img')).toBeVisible({ timeout: 15000 })
})

test('opening it shows the newest version at once', async ({ page, site }) => {
  await open(page, site)
  for (const n of ['1', '2', '3']) {
    await site.release(n, await styles(n))
    await page.goto(site.url)
    expect(await color(page)).toBe(n)
  }
  // Only the files of the last two versions are kept.
  expect(await page.evaluate(async () => {
    const cache = await caches.open('bulletproof.files'), texts = []
    for (const k of await cache.keys()) texts.push(await (await cache.match(k)).text())
    return texts.filter(t => t.includes('--test')).length
  })).toBe(2)
  site.down = true
  await page.goto(site.url)
  expect(await color(page)).toBe('3')
})

test('the version and its release notes are those of the app that is running', async ({ page, site }) => {
  await open(page, site)
  const version = page.locator('#crumbs .version'), first = await version.textContent()
  await site.release('1', { 'releases.js': "export const releases = [{ version: '9.8.7', date: '2027-01-02', notes: ['Something new.'] }]" })
  site.down = true
  await page.goto(site.url)
  await expect(version).toHaveText(first)
  site.down = false
  await page.goto(site.url)
  await expect(version).toHaveText('9.8.7beta')
  site.down = true
  await page.goto(site.url)
  await version.click()
  await expect(page.getByRole('dialog')).toContainText('Something new.')
})

test('a version that is only partly online is not used', async ({ page, site }) => {
  await open(page, site)
  site.broken = true
  await site.release('1', await styles('1'))
  await page.goto(site.url)
  await expect(page.locator('#outline .row')).toHaveCount(1)
  expect(await color(page)).toBe('')
  site.broken = false
  await site.release('1', await styles('1'))
  await page.goto(site.url)
  expect(await color(page)).toBe('1')
})

test('a connection that does not answer holds it up for a few seconds only', async ({ page, site }) => {
  await open(page, site)
  site.hangs = true
  const start = Date.now()
  await page.goto(site.url)
  await expect(page.locator('#outline .row')).toHaveCount(1)
  expect(Date.now() - start).toBeLessThan(6000)
})

test('an open page still reloads itself for a new version', async ({ page, site }) => {
  await page.clock.install()
  await open(page, site)
  await site.release('1', await styles('1'))
  await page.clock.runFor(6 * 60000)
  await expect.poll(() => color(page).catch(() => '')).toBe('1')
})

test('Google Drive works beside the service worker, and nothing of it is kept', async ({ page, context, site }) => {
  const drive = makeDrive()
  await drive.attach(context)
  await open(page, site, () => {})
  await page.getByRole('button', { name: 'Connect Google Drive', exact: true }).click()
  await page.locator('#outline .text').first().click()
  await page.keyboard.type('Garden')
  await expect.poll(() => JSON.stringify(drive.all), { timeout: 15000 }).toContain('Garden')
  await expect(page.locator('#drive')).toHaveAttribute('aria-label', /^Saved to Google Drive/, { timeout: 15000 })
  const urls = await page.evaluate(async () => (await Promise.all((await caches.keys()).map(async n => (await (await caches.open(n)).keys()).map(r => r.url)))).flat())
  expect(urls.length).toBeGreaterThan(20)
  expect(urls.filter(u => !u.startsWith(site.url))).toEqual([])
})

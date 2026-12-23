import { test, expect } from '@playwright/test'
import { createHash } from 'node:crypto'

const MIN = 60000
/** Puts a new version online: the same files, but with a new style sheet. */
async function release(page, { broken = false } = {}) {
  await page.route('**/version.json', async route => {
    const v = await (await route.fetch()).json()
    v.version = 'new'
    v.files['style.css'] = createHash('sha256').update('/* new */').digest('hex')
    await route.fulfill({ json: v })
  })
  await page.route('**/style.css', async route => route.fulfill({ contentType: 'text/css', body: broken ? '/* old */' : '/* new */' }))
}
const isNew = page => page.evaluate(() => [...document.styleSheets[0].cssRules].length === 0)

test.beforeEach(async ({ page }) => {
  page.on('pageerror', e => { throw e })
  await page.clock.install()
  await page.goto('/')
  await page.keyboard.type('Garden')
  await page.keyboard.press('Enter')
  await page.keyboard.press('Tab')
  await page.keyboard.type('seeds')
  await page.evaluate(() => { window.old = true })
})
const reloaded = page => page.evaluate(() => !window.old)

test('the page reloads after a new version, when it is not used', async ({ page }) => {
  await page.locator('.handle').first().click()
  await page.locator('#outline .text').click()
  await page.keyboard.press('Home')
  await page.keyboard.press('ArrowRight')
  await page.clock.runFor(6 * MIN)
  await page.waitForTimeout(200)
  expect(await reloaded(page)).toBe(false) // the version is the same
  await release(page)
  await page.clock.runFor(5 * MIN)
  await expect.poll(() => reloaded(page).catch(() => false)).toBe(true)
  await expect.poll(() => isNew(page)).toBe(true)
  // It shows the same page, and typing goes on at the same place.
  await expect(page.locator('#title .text')).toHaveText('Garden')
  await expect(page.locator('#outline .text')).toBeFocused()
  await page.keyboard.type('-')
  await expect(page.locator('#outline .text')).toHaveText('s-eeds')
  // It does not reload again and again if the version stays different.
  await page.evaluate(() => { window.old = true })
  await page.clock.runFor(12 * MIN)
  await page.waitForTimeout(200)
  expect(await reloaded(page)).toBe(false)
})

test('the page does not reload while it is used, or a session is running', async ({ page }) => {
  await release(page)
  for (let i = 0; i < 16; i++) {
    await page.clock.runFor(MIN / 2)
    await page.keyboard.type('x')
  }
  await page.waitForTimeout(200)
  expect(await reloaded(page)).toBe(false)
  await page.locator('#more').click() // an open menu
  await page.clock.runFor(3 * MIN)
  await page.waitForTimeout(200)
  expect(await reloaded(page)).toBe(false)
})

test('the page does not reload while only a part of a version is online', async ({ page }) => {
  await release(page, { broken: true })
  await page.clock.runFor(7 * MIN)
  await page.waitForTimeout(200)
  expect(await reloaded(page)).toBe(false)
})

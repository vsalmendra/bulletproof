// The trial of the app in a sandbox. The storage and the network of the browser
// are not there, so this also checks what takes their place.
import { test, expect } from '@playwright/test'

// Blocking the service worker would put a script in the frame that fails there.
test.use({ serviceWorkers: 'allow' })

test('the app works in a sandbox, and keeps and sends nothing', async ({ page, context }) => {
  const asked = [], errors = []
  context.on('response', r => asked.push(r.url())) // what is refused gets none
  page.on('pageerror', e => errors.push(e.message))
  await page.goto('/trial.html')
  const app = page.frameLocator('#frame'), frame = page.frames()[1]
  const first = app.locator('#outline .text').first()
  await first.click()
  await page.keyboard.type('Milk')
  await page.keyboard.press('Enter')
  await page.keyboard.press('Tab')
  await page.keyboard.type('Bread')
  await expect(app.locator('#outline .text')).toHaveText(['Milk', 'Bread'])
  await expect(page.locator('#speed')).toHaveText(/^Typing: \d+ ms$/)
  await page.keyboard.press('Control+Z')
  await page.keyboard.press('Control+Z')
  await expect(app.locator('#outline .text')).not.toHaveText(['Milk', 'Bread'])
  await page.locator('#fill').click()
  await expect.poll(() => app.locator('#outline .row').count(), { timeout: 20000 }).toBeGreaterThan(3999)
  await page.waitForTimeout(1500) // it stores the changes
  await expect(app.locator('#notices')).not.toContainText(/not saved|could not/i)

  // Nothing gets out, and the frame cannot go anywhere else.
  const tried = await frame.evaluate(async () => {
    const other = 'http://localhost:8123/privacy.html?secret'
    const fetched = await fetch(other).then(() => 'sent', () => 'refused')
    new Image().src = 'http://127.0.0.1:8123/icon.svg?secret'
    return [fetched, String(open(other)), origin, 'RTCPeerConnection' in window, localStorage.getItem('bulletproof.outlines').includes('Trial')]
  })
  expect(tried).toEqual(['refused', 'null', 'null', false, true])
  await frame.evaluate(() => { location.href = 'http://127.0.0.1:8123/?secret' }).catch(() => {})
  await page.waitForTimeout(300)
  expect(asked.filter(u => u.includes('secret'))).toEqual([])
  expect(await page.evaluate(async () => [localStorage.length, (await indexedDB.databases()).length])).toEqual([0, 0])
  expect(errors).toEqual([])

  // The page in the frame does not work outside it.
  await page.goto('/trial-frame.html')
  await expect(page).toHaveURL(/trial\.html$/)
})

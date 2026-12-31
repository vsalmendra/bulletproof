// Two places of the outline next to each other.
import { test, expect } from './page.js'

async function start(page) {
  page.on('pageerror', e => { throw e })
  await page.setViewportSize({ width: 1280, height: 700 })
  await page.goto('/')
  await page.locator('#outline .text').first().click()
  await page.evaluate(() => {
    const data = new DataTransfer()
    data.setData('text/plain', 'Work\n\tWrite\n\tRead\nHome\n\tCook')
    document.activeElement.dispatchEvent(new ClipboardEvent('paste', { clipboardData: data, bubbles: true, cancelable: true }))
  })
}
const row = (where, t) => where.locator('#outline .row').filter({ has: where.locator('.text', { hasText: new RegExp(`^${t}$`) }) })
async function beside(page, t) {
  await row(page, t).hover()
  await row(page, t).locator('.dots').click()
  await page.locator('#menu').getByText('Open at the side').click()
  const side = page.frameLocator('#side')
  await expect(side.locator('#title .text')).toHaveText(t)
  return side
}

test('an item opens next to the page, and changes show in both', async ({ page }) => {
  await start(page)
  const side = await beside(page, 'Work')
  await expect(side.locator('#outline .text')).toHaveText(['Write', 'Read'])
  await expect(page.locator('#outline .text')).toHaveText(['Work', 'Write', 'Read', 'Home', 'Cook'])
  await row(side, 'Read').locator('.text').click()
  await page.keyboard.press('End')
  await page.keyboard.type(' more')
  await expect(row(page, 'Read more')).toBeVisible()
  await row(page, 'Write').locator('.text').click()
  await page.keyboard.press('End')
  await page.keyboard.press('Enter')
  await page.keyboard.type('Sing')
  await expect(side.locator('#outline .text')).toHaveText(['Write', 'Sing', 'Read more'])
  // Each takes back its own.
  await row(side, 'Write').locator('.text').click()
  await page.keyboard.press('ControlOrMeta+z')
  await expect(side.locator('#outline .text')).toHaveText(['Write', 'Sing', 'Read'])
  await expect(page.locator('#outline .text')).toHaveText(['Work', 'Write', 'Sing', 'Read', 'Home', 'Cook'])
  // Another item goes to the same place.
  await beside(page, 'Home')
  await expect(page.locator('iframe')).toHaveCount(1)
})

test('it is there again after a reload, until it is closed', async ({ page }) => {
  await start(page)
  const side = await beside(page, 'Work')
  await row(side, 'Read').locator('.text').click()
  await page.keyboard.press('End')
  await page.keyboard.type('!')
  await row(page, 'Home').locator('.handle').click()
  await expect(page.locator('#title .text')).toHaveText('Home')
  await row(page, 'Cook').locator('.text').click()
  await page.keyboard.press('End')
  await page.keyboard.type('?')
  await page.reload()
  await expect(page.locator('#title .text')).toHaveText('Home')
  await expect(page.locator('#outline .text')).toHaveText(['Cook?'])
  await expect(side.locator('#title .text')).toHaveText('Work')
  await expect(side.locator('#outline .text')).toHaveText(['Write', 'Read!'])
  await side.locator('#unside').click()
  await expect(page.locator('#side')).toHaveCount(0)
  await page.reload()
  await expect(page.locator('#title .text')).toHaveText('Home')
  await expect(page.locator('#side')).toHaveCount(0)
})

test('only the page itself has the panes, and there is no second page on a narrow screen', async ({ page }) => {
  await start(page)
  const side = await beside(page, 'Work')
  await page.locator('#clock').click()
  await expect(page.locator('#pane')).toBeVisible()
  const a = await page.locator('#page').boundingBox(), b = await page.locator('#side').boundingBox(), c = await page.locator('#pane').boundingBox()
  expect(a.x + a.width).toBeLessThanOrEqual(b.x + 1)
  expect(b.x + b.width).toBeLessThanOrEqual(c.x + 1)
  await expect(side.locator('#pane')).toBeHidden()
  await expect(side.locator('#clock')).toBeHidden()
  await page.setViewportSize({ width: 800, height: 700 })
  await expect(page.locator('#side')).toBeHidden()
  await page.locator('#more').click()
  await expect(page.locator('#menu').getByText('Side by side')).toHaveCount(0)
})

test('nothing can be changed at the side while the page is read only', async ({ page }) => {
  await start(page)
  const side = await beside(page, 'Work')
  await page.locator('#more').click()
  await page.locator('#menu').getByText('Read only').click()
  await expect(side.locator('body')).toHaveClass(/reading/)
  await page.locator('#reading').click()
  await expect(side.locator('body')).not.toHaveClass(/reading/)
})

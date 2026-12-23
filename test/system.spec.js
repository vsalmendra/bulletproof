import { test, expect } from './page.js'

const row = (page, text) => page.locator('#outline .row').filter({ has: page.locator('.text').getByText(text, { exact: true }) })
const button = (page, name) => page.locator('.pane:visible').getByRole('button', { name, exact: true })
const texts = page => page.$$eval('#outline .row', all => all.map(r => '  '.repeat(r.getAttribute('aria-level') - 1) + r.querySelector('.text').textContent))

/** An outline with tracked time and a page of a day. */
test.beforeEach(async ({ page }) => {
  page.on('pageerror', e => { throw e })
  page.on('console', m => { if (m.type() === 'error') throw new Error(m.text()) })
  await page.clock.install({ time: new Date('2026-12-15T12:00:00') })
  await page.goto('/')
  await page.keyboard.type('Garden')
  await page.locator('#outline .handle').click()
  await page.locator('#clock').click()
  await track(page, 10)
  await page.locator('#days').click()
  await button(page, 'Write on this day').click()
  await page.keyboard.type('Rain')
  await page.locator('#days').click()
  await page.locator('#crumbs .home').click()
})

async function track(page, minutes) {
  await button(page, 'Track time').click()
  await page.clock.runFor(minutes * 60000)
  await button(page, 'Pause').click()
}
async function unfold(page, text) {
  await row(page, text).hover()
  await row(page, text).locator('.fold').click()
}

test('the items of the app itself look different', async ({ page }) => {
  await unfold(page, 'Time tracking')
  await unfold(page, 'Calendar')
  for (const name of ['Time tracking', 'Sessions', 'Time entries', 'Calendar']) {
    await expect(row(page, name)).toHaveClass(/ system/)
    await expect(row(page, name).locator('.handle svg')).toBeVisible()
  }
  for (const name of ['Garden', '2026-12-15', 'Rain']) {
    await expect(row(page, name)).not.toHaveClass(/ system/)
    await expect(row(page, name).locator('.handle svg')).toHaveCount(0)
  }
  // The icon works like a bullet, and is next to the title of the page.
  await row(page, 'Time tracking').locator('.handle svg').click()
  await expect(page.locator('#title')).toHaveClass(/system/)
  await expect(page.locator('#title svg')).toBeVisible()
  await row(page, 'Time entries').locator('.handle').click()
  await expect(page.locator('#title .text')).toHaveText('Time entries')
  await page.locator('#crumbs .home').click()
  await row(page, 'Garden').locator('.handle').click()
  await expect(page.locator('#title svg')).toHaveCount(0)
})

test('they can be renamed and moved, and deleting them can be undone', async ({ page }) => {
  await row(page, 'Time tracking').locator('.text').click()
  await page.keyboard.press('Control+A')
  await page.keyboard.type('Hours')
  await page.keyboard.press('Alt+Shift+ArrowUp')
  await page.keyboard.press('Alt+Shift+ArrowDown')
  await page.keyboard.press('Tab')
  expect(await texts(page)).toEqual(['Garden', '  Hours', 'Calendar'])
  await expect(row(page, 'Hours')).toHaveClass(/ system/)
  // Time still goes there.
  await row(page, 'Garden').locator('.handle').click()
  await page.locator('#clock').click()
  await track(page, 5)
  await expect(page.locator('.pane .total')).toContainText('15min')
  await expect(row(page, 'Hours')).toHaveCount(1)
  // Without it nothing is tracked, until it is needed again.
  await row(page, 'Hours').locator('.text').click()
  await page.keyboard.press('Control+Shift+Backspace')
  await expect(page.locator('.pane:visible')).toContainText('No time tracked.')
  await page.keyboard.press('Control+Z')
  await expect(page.locator('.pane .total')).toContainText('15min')
  await row(page, 'Hours').locator('.text').click()
  await page.keyboard.press('Control+Shift+Backspace')
  await track(page, 1)
  await expect(page.locator('.pane .total')).toContainText('1min')
  await page.locator('#crumbs .home').click()
  expect(await texts(page)).toEqual(['Garden', 'Calendar', 'Time tracking'])
  // A copy is an ordinary item.
  await row(page, 'Calendar').locator('.text').click()
  await page.keyboard.press('Alt+Shift+D')
  await expect(row(page, 'Calendar')).toHaveCount(2)
  await expect(page.locator('#outline .row.system')).toHaveCount(2)
})

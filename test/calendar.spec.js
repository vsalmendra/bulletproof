import { test, expect } from './page.js'

test.beforeEach(async ({ page }) => {
  page.on('pageerror', e => { throw e })
  page.on('console', m => { if (m.type() === 'error') throw new Error(m.text()) })
  await page.clock.install({ time: new Date('2026-12-15T12:00:00') })
  await page.goto('/')
  await page.evaluate(() => {
    const d = new DataTransfer()
    d.setData('text/plain', 'Garden\n\tDig the beds 2026-12-15\n\tOrder seeds on 4 Jan 2027\nHouse')
    document.activeElement.dispatchEvent(new ClipboardEvent('paste', { clipboardData: d, bubbles: true, cancelable: true }))
  })
})
const calendar = page => page.locator('#calendar')
const day = (page, name) => calendar(page).getByRole('button', { name })
const texts = page => page.$$eval('#outline .text', all => all.map(t => t.textContent))

test('items with a date are in the calendar', async ({ page }) => {
  await page.locator('#days').click()
  await expect(calendar(page).locator('.month h2')).toHaveText('December 2026')
  await expect(calendar(page).locator('.has')).toHaveText(['15'])
  await expect(calendar(page).locator('.found')).toHaveText(['Dig the beds 2026-12-15Garden'])
  // Typing a date adds the item.
  await page.locator('#outline .text').last().click()
  await page.keyboard.press('End')
  await page.keyboard.type(' paint Dec 24, 2026')
  await page.clock.runFor(1000)
  await expect(calendar(page).locator('.has')).toHaveText(['15', '24'])
  await day(page, 'Next month').click()
  await day(page, '4 January, 1 item').click()
  await calendar(page).locator('.found').click()
  await expect(page.locator('#title .text')).toHaveText('Garden')
  await expect(page.locator('#outline .text').nth(1)).toBeFocused()
})

test('sessions and entries land in the calendar', async ({ page }) => {
  await page.locator('.row .handle').first().click()
  await page.locator('#clock').click()
  const pane = page.locator('#pane')
  await pane.getByRole('button', { name: 'Use this page as timed tasks' }).click()
  await pane.getByRole('button', { name: 'Track time' }).click()
  await pane.getByRole('button', { name: 'Start session' }).click()
  await page.clock.runFor(60000)
  await pane.getByRole('button', { name: 'Stop all' }).click()
  await page.locator('#days').click()
  await expect(pane).toBeHidden()
  await expect(calendar(page).locator('.found')).toHaveText([/^Dig the beds/, /^2026-12-15T12:00Time tracking › Sessions/, /^2026-12-15 12:00 – 12:01 Garden/])
  await page.locator('#clock').click()
  await expect(calendar(page)).toBeHidden()
})

test('writing on a day', async ({ page }) => {
  await page.locator('#days').click()
  await day(page, '20 December').click()
  await day(page, 'Write on this day').click()
  await expect(page.locator('#title .text')).toHaveText('2026-12-20')
  await page.keyboard.type('Rest')
  await page.clock.runFor(1000)
  await expect(calendar(page).locator('.has')).toHaveText(['15', '20'])
  await page.locator('#crumbs .home').click()
  expect(await texts(page)).toEqual(['Garden', 'Dig the beds 2026-12-15', 'Order seeds on 4 Jan 2027', 'House', 'Calendar'])
  await day(page, 'Open the page of this day').click()
  expect(await texts(page)).toEqual(['Rest'])
})

test('an item with a date and a time reminds of itself', async ({ page }) => {
  await page.addInitScript(() => {
    window.told = []
    window.Notification = class { static permission = 'default'; static async requestPermission() { Notification.permission = 'granted' } constructor(title, { body }) { told.push([title, body]); this.close = () => {} } }
  })
  await page.reload()
  const row = text => page.locator('#outline .row').filter({ hasText: text }), k = page.keyboard, notices = page.locator('#notices')
  await page.locator('#outline .text').first().click()
  await k.press('End')
  for (const t of ['2026-12-15 12:05 call Ana', 'on 15 Dec 2026 at 12h10 the bus', 'no date 12:05', '2026-12-15 12:05 is over', '2026-12-16 lunch 9h']) { await k.press('Enter'); await k.type(t) }
  await row('is over').locator('.text').click()
  await k.press('Control+Enter')
  await page.clock.runFor(2000)
  for (const [t, rings] of [['call Ana', true], ['the bus', true], ['no date', false], ['is over', false], ['lunch', true]]) await expect(row(t).and(page.locator('[data-rings]'))).toHaveCount(rings ? 1 : 0)
  await notices.getByRole('button', { name: 'Allow' }).click()
  await page.clock.runFor(4 * 60000)
  await expect(notices).not.toContainText('Reminder for')
  await page.clock.runFor(70000)
  await expect(notices).toContainText('Reminder for 12:05: 2026-12-15 12:05 call Ana')
  expect(await page.evaluate(() => told)).toEqual([['2026-12-15 12:05 call Ana', '12:05']])
  await expect(row('call Ana').and(page.locator('[data-rings]'))).toHaveCount(0)
  await notices.getByRole('button', { name: 'Show' }).click()
  await expect(page.locator('#outline .text:focus')).toHaveText('2026-12-15 12:05 call Ana')

  // On the page of a day, a time is enough.
  await page.locator('#days').click()
  await page.getByRole('button', { name: 'Write on this day' }).click()
  await k.type('12:07 water the plants')
  await page.clock.runFor(130000)
  await expect(notices).toContainText('Reminder for 12:07: 12:07 water the plants')

  // What was missed is shown when the app is opened again.
  await page.goto('/LICENSE.txt')
  await page.clock.runFor(20 * 60000)
  await page.goto('/')
  await page.clock.runFor(8000)
  await expect(notices).toContainText('Reminder for 12:10: on 15 Dec 2026 at 12h10 the bus')
  await expect(notices).not.toContainText('call Ana')
})

import { test, expect } from './page.js'

test('the time of a task can be edited', async ({ page }) => {
  page.on('pageerror', e => { throw e })
  await page.goto('/')
  const k = page.keyboard
  await k.type('List')
  await k.press('Enter')
  await k.press('Tab')
  await k.type('write')
  const menu = async (i, name) => {
    await page.locator('#outline .row').nth(i).hover()
    await page.locator('#outline .dots').nth(i).click()
    await page.getByRole('menuitem', { name }).click()
  }
  await menu(0, 'Use as timed tasks')
  await expect(page.locator('.task .guess')).toHaveText('~10min')
  await page.locator('.task .guess').click()
  await expect(page.getByLabel('Allotted minutes')).toBeFocused()
  await k.type('45')
  await page.getByLabel('Minutes', { exact: true }).fill('20')
  await k.press('Enter')
  await expect(page.locator('.task .guess')).toHaveText('~45min')
  await expect(page.locator('.task .time')).toHaveText('20:00')
  await expect(page.locator('.estimate')).toContainText('Estimate left: 45min (1 task)')
  await menu(0, 'Edit time…')
  await page.getByLabel('Hours').fill('1')
  await page.getByRole('button', { name: 'Save', exact: true }).click()
  await expect(page.locator('.task .time')).toHaveText('1:20:00')
  await page.reload()
  await expect(page.locator('.task .time')).toHaveText('1:20:00')
})

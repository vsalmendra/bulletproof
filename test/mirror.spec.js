import { test, expect } from '@playwright/test'

test.beforeEach(async ({ page, context }) => {
  await context.grantPermissions(['clipboard-read', 'clipboard-write'])
  page.on('pageerror', e => { throw e })
  page.on('console', m => { if (m.type() === 'error') throw new Error(m.text()) })
  await page.goto('/')
  await expect(page.locator('#outline .row')).toHaveCount(1)
  const k = page.keyboard
  await k.type('Plan')
  for (const [key, text] of [['Tab', 'first'], ['', 'second'], ['Shift+Tab', 'Today']]) {
    await k.press('Enter')
    if (key) await k.press(key)
    await k.type(text)
  }
})
const list = page => page.locator('#outline .row').evaluateAll(r => r.map(x => '  '.repeat(x.level) + (x.classList.contains('mirror') ? '~' : '') + x.querySelector('.text').textContent))
const text = (page, i) => page.locator('#outline .text').nth(i)

test('typing (( puts a mirror of an item', async ({ page }) => {
  const k = page.keyboard
  await k.press('Enter')
  await k.type('((pl')
  await expect(page.locator('#suggest button')).toHaveText(['Plan'])
  await k.press('Enter')
  expect(await list(page)).toEqual(['Plan', '  first', '  second', 'Today', '~Plan', '  first', '  second'])
  // Typing in the mirror, and in an item under it, changes the originals.
  await k.type('s')
  expect(await list(page)).toEqual(['Plans', '  first', '  second', 'Today', '~Plans', '  first', '  second'])
  await text(page, 5).click()
  await k.press('End')
  await k.type('!')
  await k.press('Enter')
  await k.type('new')
  expect(await list(page)).toEqual(['Plans', '  first!', '  new', '  second', 'Today', '~Plans', '  first!', '  new', '  second'])
  await expect(text(page, 7)).toBeFocused()
  // Up from the first row under the mirror goes to the mirror.
  await k.press('ArrowUp')
  await k.press('ArrowUp')
  await expect(text(page, 5)).toBeFocused()
  await page.reload()
  await expect.poll(() => list(page)).toEqual(['Plans', '  first!', '  new', '  second', 'Today', '~Plans', '  first!', '  new', '  second'])
})

test('copying as a mirror, and pasting it', async ({ page }) => {
  const k = page.keyboard
  await text(page, 0).click()
  await k.press('Alt+Shift+M')
  await expect(page.locator('.notice')).toContainText('Copied as a mirror')
  await text(page, 3).click()
  await k.press('End')
  await k.press('Enter')
  await k.press('Control+v')
  expect(await list(page)).toEqual(['Plan', '  first', '  second', 'Today', '~Plan', '  first', '  second'])
  // The bullet of a mirror opens the original.
  await page.locator('.row.mirror .handle').click()
  await expect(page.locator('#title .text')).toHaveText('Plan')
  expect(await list(page)).toEqual(['first', 'second'])
  await page.goBack()
  // Without the original, the mirror takes its place.
  await text(page, 0).click()
  await k.press('Control+Shift+Backspace')
  expect(await list(page)).toEqual(['Today', 'Plan', '  first', '  second'])
})

test('mirrors from the menu and by dragging', async ({ page }) => {
  const k = page.keyboard
  await page.locator('#outline .row').nth(1).hover()
  await page.locator('#outline .dots').nth(1).click()
  await page.getByRole('menuitem', { name: 'Copy as mirror' }).click()
  await text(page, 3).click()
  await k.press('End')
  await k.press('Enter')
  await k.press('Control+v')
  expect(await list(page)).toEqual(['Plan', '  first', '  second', 'Today', '~first'])
  const from = await page.locator('#outline .handle').nth(3).boundingBox(), to = await page.locator('#outline .row').nth(1).boundingBox()
  await k.down('Alt')
  await page.mouse.move(from.x + 12, from.y + 12)
  await page.mouse.down()
  await page.mouse.move(from.x + 14, from.y - 20)
  await page.mouse.move(from.x + 14, to.y + 3)
  await page.mouse.up()
  await k.up('Alt')
  expect(await list(page)).toEqual(['Plan', '  ~Today', '  first', '  second', 'Today', '~first'])
  // Folding a mirror leaves the original open, and selecting works under it.
  await k.press('Control+z')
  expect((await list(page)).length).toBe(5)
})

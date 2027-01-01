// Markdown documents on the clipboard and as files.
import { readFileSync } from 'node:fs'
import { test, expect } from './page.js'

test.use({ permissions: ['clipboard-read', 'clipboard-write'] })
const doc = '# Trip\n\n- Pack **boots**\n\n## Food\n\n- [ ] bread\n'
async function start(page) {
  page.on('pageerror', e => { throw e })
  await page.goto('/')
  await page.evaluate(t => navigator.clipboard.writeText(t), doc)
  await page.locator('#outline .text').first().click()
}

test('a Markdown document is pasted as items, copied and downloaded', async ({ page }) => {
  await start(page)
  await page.keyboard.press('Control+V')
  await expect(page.locator('#outline .text')).toHaveText(['Trip', 'Pack boots', 'Food', 'bread'])
  await expect(page.locator('#outline .text .f-b')).toHaveText('boots')
  const row = page.locator('#outline .row', { hasText: 'Trip' }).first()
  await row.hover()
  await row.locator('.dots').click()
  await page.getByRole('menuitem', { name: 'Copy as Markdown' }).click()
  await expect(page.locator('#notices')).toContainText('Copied as Markdown')
  expect(await page.evaluate(() => navigator.clipboard.readText())).toBe(doc)

  const wait = page.waitForEvent('download')
  await page.locator('#more').click()
  await page.getByRole('menuitem', { name: 'Download as Markdown' }).click()
  const file = await wait
  expect(file.suggestedFilename()).toMatch(/\.md$/)
  expect(readFileSync(await file.path(), 'utf8')).toBe(doc)
})

test('Ctrl+Shift+V makes one code block', async ({ page }) => {
  await start(page)
  await page.keyboard.press('Control+Shift+V')
  await expect(page.locator('#outline .k-code')).toHaveCount(1)
  await expect(page.locator('#outline .k-code .shown')).toContainText('# Trip')
  await page.keyboard.press('Control+Z')
  await page.keyboard.press('Control+V')
  await expect(page.locator('#outline .row')).toHaveCount(4)
})

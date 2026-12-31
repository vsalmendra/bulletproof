// Code blocks: colours, and diagrams.
import { test, expect } from './page.js'

const block = page => page.locator('#outline .row.k-code')
async function code(page, name, text) {
  page.on('pageerror', e => { throw e })
  page.on('console', m => { if (m.type() === 'error') throw new Error(m.text()) })
  await page.goto('/')
  await page.locator('#outline .text').first().click()
  await page.keyboard.type(`${name} /code`)
  await page.keyboard.press('Enter')
  await expect(page.locator('.note:focus')).toBeVisible()
  await page.keyboard.insertText(text)
}

test('code has colours until it is edited', async ({ page }) => {
  await code(page, 'js', "const a = 'x' // why\nreturn 42")
  await expect(block(page).locator('.shown')).toBeHidden()
  await page.locator('#add').click()
  const shown = block(page).locator('.shown')
  await expect(shown).toHaveText("const a = 'x' // why\nreturn 42")
  for (const [kind, all] of [['word', ['const', 'return']], ['quoted', ["'x'"]], ['comment', ['// why']], ['number', ['42']]]) await expect(shown.locator(`.t-${kind}`)).toHaveText(all)
  await expect(block(page).locator('.note')).toHaveCSS('opacity', '0')
  // A click writes where it was.
  const b = await shown.locator('.t-number').boundingBox()
  await page.mouse.click(b.x + b.width - 1, b.y + b.height / 2)
  await expect(page.locator('.note:focus')).toBeVisible()
  await expect(shown).toBeHidden()
  await page.keyboard.type('0')
  await page.locator('#outline .text').last().click()
  await expect(shown.locator('.t-number')).toHaveText('420')
})

test('Mermaid becomes a diagram', async ({ page }) => {
  await code(page, 'mermaid', 'graph TD\n  A[Seeds] --> B{Rain?}\n  B -->|yes| C[Flowers]')
  await page.locator('#add').click()
  const image = block(page).locator('.shown img')
  await expect(image).toBeVisible({ timeout: 15000 })
  await expect.poll(() => image.evaluate(i => i.naturalWidth)).toBeGreaterThan(50)
  // What is wrong with it is said, and the code stays.
  await image.click()
  await page.keyboard.press('Control+A')
  await page.keyboard.insertText('graph TD\n  A[Seeds --> ')
  await page.locator('#outline .text').last().click()
  await expect(block(page).locator('.wrong')).toContainText('cannot be drawn', { timeout: 15000 })
  await expect(block(page).locator('pre')).toContainText('A[Seeds -->')
})

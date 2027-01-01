// Code blocks: colours, and diagrams.
import { test, expect } from './page.js'

// To block them, Playwright runs a script in every frame, which one with a sandbox refuses.
test.use({ serviceWorkers: 'allow' })

const block = page => page.locator('#outline .row.k-code')
async function code(page, name, text) {
  page.on('pageerror', e => { throw e })
  page.on('console', m => { if (m.type() === 'error' && !m.text().includes('https://example.com/refused')) throw new Error(m.text()) })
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
  // The library cannot reach the app or other sites.
  const inner = page.frames().find(f => f.parentFrame()?.url().endsWith('/diagram.html'))
  expect(await inner.evaluate(async () => {
    const no = f => { try { f(); return false } catch { return true } }
    const sent = await fetch('https://example.com/refused').catch(() => 'refused')
    return [self.origin, typeof mermaid, no(() => parent.document), no(() => top.document), no(() => localStorage.length), no(() => indexedDB.open('x').result), sent]
  })).toEqual(['null', 'object', true, true, true, true, 'refused'])
  // What is wrong with it is said, and the code stays.
  await image.click()
  await page.keyboard.press('Control+A')
  await page.keyboard.insertText('graph TD\n  A[Seeds --> ')
  await page.locator('#outline .text').last().click()
  await expect(block(page).locator('.wrong')).toContainText('cannot be drawn', { timeout: 15000 })
  await expect(block(page).locator('pre')).toContainText('A[Seeds -->')
})

const NOTE = `# Garden

Some **bold**, *slanted*, ~~old~~ and \`code\` text,
on two lines. See [the site](https://example.com/a_(b)) and [this](javascript:alert(1)).

- [x] Dig
- [ ] Sow
  1. Peas
  2. Beans

> Slow is fine

| What | When |
| --- | --- |
| Peas | **March** |

---
\`\`\`js
const a = 1
\`\`\`
`

test('Markdown is shown with its formatting', async ({ page }) => {
  await page.goto('/')
  await page.locator('#outline .text').first().click()
  await page.keyboard.type('Plans')
  await page.keyboard.press('Enter')
  await page.keyboard.press('Tab')
  await page.keyboard.type('notes /markdown')
  await page.keyboard.press('Enter')
  await expect(page.locator('.note:focus')).toBeVisible()
  await expect(block(page).locator('.text')).toHaveText('markdown notes')
  await page.keyboard.insertText(NOTE)
  await page.locator('#add').click()
  const sheet = block(page).locator('.sheet')
  await expect(sheet.locator('h1')).toHaveText('Garden')
  await expect(sheet.locator('p').first()).toHaveText('Some bold, slanted, old and code text, on two lines. See the site and [this](javascript:alert(1)).')
  for (const [kind, text] of [['b', 'bold'], ['i', 'slanted'], ['s', 'old'], ['c', 'code']]) await expect(sheet.locator('p').first().locator(`.f-${kind}`)).toHaveText(text)
  await expect(sheet.locator('.link')).toHaveAttribute('data-href', 'https://example.com/a_(b)')
  await expect(sheet.locator('.entry')).toHaveText(['Dig', 'Sow', '1.Peas', '2.Beans'])
  await expect(sheet.locator('.entry').first().locator('input')).toBeChecked()
  await expect(sheet.locator('blockquote')).toHaveText('Slow is fine')
  await expect(sheet.locator('td')).toHaveText(['Peas', 'March'])
  await expect(sheet.locator('pre .t-word')).toHaveText('const')
  // It is long, so the outline shows only its beginning.
  expect((await block(page).locator('.shown').boundingBox()).height).toBeLessThan(400)
  await block(page).locator('.whole').click()
  // On its own page, the item around it is named, but not as the title.
  await expect(page.locator('#title .sheet h1')).toHaveText('Garden')
  await expect(page.locator('#place')).toHaveText('Part ofPlans')
  await expect(page).toHaveTitle('Plans – Bulletproof')
  await expect(page.locator('#title .whole')).toBeHidden()
  // A click writes at that part.
  await page.locator('#title blockquote').click()
  await page.keyboard.press('Shift+ArrowRight')
  await page.keyboard.type('#')
  await page.keyboard.press('Escape')
  await page.evaluate(() => document.activeElement.blur())
  await expect(page.locator('#title h1')).toHaveText(['Garden', 'Slow is fine'])
  await page.locator('#place').click()
  await expect(page.locator('#title .text')).toHaveText('Plans')
  await expect(page.locator('#place')).toHaveCount(0)
})

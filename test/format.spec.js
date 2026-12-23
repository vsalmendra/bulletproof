import { test, expect } from '@playwright/test'

test.beforeEach(async ({ page }) => {
  page.on('pageerror', e => { throw e })
  page.on('console', m => { if (m.type() === 'error') throw new Error(m.text()) })
  await page.goto('/')
  await expect(page.locator('#outline .row')).toHaveCount(1)
})
const text = (page, i = 0) => page.locator('#outline .text').nth(i)
const html = (page, i = 0) => text(page, i).evaluate(e => [...e.childNodes].map(n => n.nodeType === 3 ? n.textContent : `[${n.className}:${n.textContent}]`).join(''))
const select = (page, a, b, i = 0) => text(page, i).evaluate((e, [a, b]) => {
  e.focus()
  const spot = n => { for (const t of document.createTreeWalker(e, 4) && [...e.childNodes]) { const node = t.firstChild ?? t; if (n <= node.length) return [node, n]; n -= node.length } }
  getSelection().setBaseAndExtent(...spot(a), ...spot(b))
}, [a, b])

test('formatting with keys and with the bar', async ({ page }) => {
  const k = page.keyboard
  await k.type('one two three')
  await select(page, 4, 7)
  await k.press('Control+b')
  expect(await html(page)).toBe('one [f-b:two] three')
  // The selection stays, so another style can follow.
  await page.locator('#format').getByRole('button', { name: /^Highlight \(/ }).click()
  expect(await html(page)).toBe('one [f-b f-bg-yellow:two] three')
  await page.locator('#format').getByRole('button', { name: 'Colours' }).click()
  await page.locator('#format').getByRole('button', { name: 'Highlight: green' }).click()
  await expect.poll(() => html(page)).toBe('one [f-b f-bg-green:two] three')
  await k.press('Control+b')
  await k.press('Control+Shift+x')
  expect(await html(page)).toBe('one [f-bg-green f-s:two] three')
  await k.press('Control+z')
  expect(await html(page)).toBe('one [f-bg-green:two] three')
  await page.reload()
  await expect.poll(() => html(page)).toBe('one [f-bg-green:two] three')
})

test('a style for what is typed next', async ({ page }) => {
  const k = page.keyboard
  await k.type('a ')
  await k.press('Control+b')
  await k.type('bold')
  await k.press('Control+b')
  await k.type(' plain')
  expect(await html(page)).toBe('a [f-b:bold] plain')
  expect(await text(page).textContent()).toBe('a bold plain')
})

test('formatting several items', async ({ page }) => {
  const k = page.keyboard
  await k.type('one')
  await k.press('Enter')
  await k.type('two')
  await k.press('Shift+ArrowUp')
  await k.press('Shift+ArrowUp')
  await k.press('Control+i')
  expect([await html(page, 0), await html(page, 1)]).toEqual(['[f-i:one]', '[f-i:two]'])
  await k.press('Control+i')
  expect([await html(page, 0), await html(page, 1)]).toEqual(['one', 'two'])
})

test('links', async ({ page, context }) => {
  const k = page.keyboard
  await k.type('see the site')
  await select(page, 8, 12)
  await k.press('Control+k')
  await page.locator('.linkbox').fill('example.org/a b')
  await k.press('Enter')
  expect(await html(page)).toBe('see the [link:site]')
  await expect(page.locator('.link')).toHaveAttribute('data-href', 'https://example.org/a%20b')
  // Typing after a link does not make it longer.
  await k.press('End')
  await k.type(' now')
  expect(await html(page)).toBe('see the [link:site] now')
  await select(page, 9, 9)
  await k.press('Control+k')
  await page.getByRole('button', { name: 'Remove link' }).click()
  expect(await html(page)).toBe('see the site now')
})

test('tags are suggested', async ({ page }) => {
  const k = page.keyboard
  await k.type('a #garden ')
  await k.press('Enter')
  await k.type('b #ga')
  await expect(page.locator('#suggest button')).toHaveText(['#garden1'])
  await k.press('Tab')
  await k.type('c')
  expect(await text(page, 1).textContent()).toBe('b #garden c')
  await k.press('Enter')
  await k.type('#g')
  await k.press('Enter') // ends the item, because nothing was chosen
  await expect(page.locator('#outline .row')).toHaveCount(4)
  await page.locator('.tag', { hasText: '#garden' }).first().click()
  await expect(page.locator('#outline .row')).toHaveCount(2)
  await page.locator('.tag', { hasText: '#garden' }).first().click()
  await expect(page.locator('#outline .row')).toHaveCount(4)
})

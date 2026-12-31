// Going to items, moving them by name, stars, and commands with "/".
import { test, expect } from './page.js'

const rows = page => page.$$eval('#outline .row', all => all.map(r => '  '.repeat(r.getAttribute('aria-level') - 1) + r.querySelector('.text').textContent))
const expectRows = (page, want) => expect.poll(() => rows(page)).toEqual(want)
const row = (page, text) => page.locator('#outline .row').filter({ has: page.locator('.text').getByText(text, { exact: true }) })
const text = (page, name) => row(page, name).locator('.text')
const picks = page => page.$$eval('.choices button > span', all => all.map(b => b.textContent))
const start = async (page, outline) => {
  page.on('pageerror', e => { throw e })
  await page.goto('/')
  await expect(page.locator('#outline .row')).toHaveCount(1)
  await page.evaluate(outline => {
    const d = new DataTransfer()
    d.setData('text/plain', outline)
    document.activeElement.dispatchEvent(new ClipboardEvent('paste', { clipboardData: d, bubbles: true, cancelable: true }))
  }, outline)
}

test('moving to another place by its name', async ({ page }) => {
  await start(page, 'Work\n\tcall Ana\n\t\tabout the garden\n\twrite\nGarden\n\tseeds')
  const k = page.keyboard
  await text(page, 'call Ana').click()
  await k.press('End')
  await k.type(' /mov')
  await expect(page.locator('#suggest')).toContainText('Move to…')
  await k.press('Enter')
  await expect(page.locator('#dialog')).toContainText('Move “call Ana')
  await k.type('garden')
  // Not into itself.
  expect(await picks(page)).toEqual(['Garden'])
  await k.press('Enter')
  await expectRows(page, ['Work', '  write', 'Garden', '  seeds', '  call Ana ', '    about the garden'])
  await expect(page.locator('#notices')).toContainText('Moved to “Garden”.')
  await page.locator('#notices').getByRole('button', { name: 'Undo' }).click()
  await expectRows(page, ['Work', '  call Ana ', '    about the garden', '  write', 'Garden', '  seeds'])
  // Several, to the top level.
  await text(page, 'write').click()
  await k.press('Shift+ArrowUp')
  await k.press('Shift+ArrowUp')
  await row(page, 'write').locator('.dots').click()
  await page.getByRole('menuitem', { name: 'Move to…' }).click()
  await k.type('home')
  await k.press('Enter')
  await expectRows(page, ['Work', 'Garden', '  seeds', 'call Ana ', '  about the garden', 'write'])
})

test('stars, and going to an item by its name', async ({ page }) => {
  await start(page, 'Work\n\tcall Ana\nGarden\n\tseeds #buy')
  const k = page.keyboard
  await k.press('Control+j')
  await expect(page.locator('.chooser .hint')).toBeVisible()
  await k.type('ana')
  await k.press('Enter')
  await expect(page.locator('#title')).toHaveText('call Ana')
  await page.locator('#jump').click()
  await page.getByRole('button', { name: 'Star this page' }).click()
  await page.locator('#crumbs .home').click()
  await page.locator('#search').fill('#buy OR ana')
  await expectRows(page, ['Work', '  call Ana', 'Garden', '  seeds #buy'])
  await page.locator('#jump').click()
  await page.getByRole('button', { name: 'Star this search' }).click()
  await page.locator('#search').fill('')
  await expectRows(page, ['Work', '  call Ana', 'Garden', '  seeds #buy', 'Starred searches'])
  await page.reload()
  await page.locator('#jump').click()
  expect(await picks(page)).toEqual(['call Ana', '#buy OR ana'])
  await page.locator('.choices').getByText('#buy OR ana').click()
  await expect(page.locator('#search')).toHaveValue('#buy OR ana')
  await page.locator('#jump').click()
  await page.getByRole('button', { name: 'Take the star off this search' }).click()
  await page.locator('#jump').click()
  expect(await picks(page)).toEqual(['call Ana'])
})

test('commands with /', async ({ page }) => {
  await start(page, 'milk')
  const k = page.keyboard
  await k.press('End')
  await k.type(' or 1/2 / 3')
  await expect(page.locator('#suggest')).toBeHidden()
  await k.press('Enter')
  await k.type('/tod')
  await k.press('Enter')
  await expect.poll(async () => (await rows(page))[1]).toMatch(/^\d{4}-\d\d-\d\d$/)
  await k.type(' /comp')
  await k.press('Enter')
  await expect(page.locator('#outline .row').nth(1)).toHaveClass(/done/)
  // The cursor is still there, and other words are left alone.
  await k.type('/xyz')
  await expect(page.locator('#suggest')).toBeHidden()
  expect((await rows(page))[1]).toMatch(/ \/xyz$/)
})

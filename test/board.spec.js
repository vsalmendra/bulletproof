// Boards: the items under an item as columns with cards.
import { test, expect } from './page.js'

const titles = page => page.locator('#outline').evaluate(o => [...o.querySelectorAll('.column')].map(c => [c.querySelector(':scope > .row .text').textContent, ...[...c.querySelectorAll('.card')].map(k => [...k.querySelectorAll('.text')].map(t => t.textContent).join('/'))].join('|')))
const text = (page, t) => page.locator('.text').filter({ hasText: new RegExp(`^${t}\\s*$`) })
const handle = (page, t) => page.locator('#outline .row').filter({ has: page.locator('.text', { hasText: new RegExp(`^${t}\\s*$`) }) }).locator('.handle')

async function start(page) {
  page.on('pageerror', e => { throw e })
  await page.goto('/')
  await page.locator('#outline .text').first().click()
  await page.evaluate(() => {
    const data = new DataTransfer()
    data.setData('text/plain', 'Work\n\tTo do\n\t\tWrite\n\t\t\tFirst line\n\t\tRead\n\tDoing\n\t\tPaint\n\tDone')
    document.activeElement.dispatchEvent(new ClipboardEvent('paste', { clipboardData: data, bubbles: true, cancelable: true }))
  })
  await text(page, 'Work').click()
  await page.keyboard.press('End')
  await page.keyboard.type(' /board')
  await page.keyboard.press('Enter')
  await expect(page.locator('.column')).toHaveCount(3)
}
/** Drags the bullet of an item to a place on another element. */
async function drag(page, from, to, dx, dy, look) {
  const a = await handle(page, from).boundingBox(), b = await to.boundingBox()
  await page.mouse.move(a.x + a.width / 2, a.y + a.height / 2)
  await page.mouse.down()
  await page.mouse.move(b.x + b.width / 2, b.y + b.height / 2, { steps: 3 })
  await page.mouse.move(b.x + b.width * dx, b.y + b.height * dy, { steps: 3 })
  await look?.()
  await page.mouse.up()
}
const card = (page, t) => page.locator('.card').filter({ has: text(page, t) })
const column = (page, n) => page.locator('.column').nth(n)

test('an item is shown as a board and as a list again', async ({ page }) => {
  await start(page)
  expect(await titles(page)).toEqual(['To do|Write/First line|Read', 'Doing|Paint', 'Done'])
  await page.reload()
  await expect(page.locator('.column')).toHaveCount(3)
  await page.locator('#crumbs .home').click()
  await expect(page.locator('.column')).toHaveCount(0)
  await expect(page.locator('.row.isboard')).toHaveCount(1)
  await handle(page, 'Work').click()
  await expect(page.locator('.column')).toHaveCount(3)
  await page.locator('#more').click()
  await page.getByText('Show as a list', { exact: true }).click()
  await expect(page.locator('.column')).toHaveCount(0)
  await expect(page.locator('#outline > .row')).toHaveCount(7)
})

test('cards and columns are added', async ({ page }) => {
  await start(page)
  await column(page, 1).locator('.addcard').click()
  await page.keyboard.type('Sing')
  await column(page, 2).locator('.addcard').click()
  await page.keyboard.type('Sleep')
  await page.keyboard.press('Enter')
  await page.keyboard.type('Eat')
  await page.locator('.addcolumn').click()
  await page.keyboard.type('Later')
  expect(await titles(page)).toEqual(['To do|Write/First line|Read', 'Doing|Paint|Sing', 'Done|Sleep|Eat', 'Later'])
})

test('cards are dragged next to others and into columns', async ({ page }) => {
  await start(page)
  await drag(page, 'Write', card(page, 'Paint'), 0.5, 0.2, () => expect(page.locator('#drop')).toBeVisible())
  expect(await titles(page)).toEqual(['To do|Read', 'Doing|Write/First line|Paint', 'Done'])
  await drag(page, 'Paint', column(page, 2), 0.5, 0.8)
  expect(await titles(page)).toEqual(['To do|Read', 'Doing|Write/First line', 'Done|Paint'])
  // One in a card becomes a card.
  await drag(page, 'First line', card(page, 'Read'), 0.5, 0.9)
  expect(await titles(page)).toEqual(['To do|Read|First line', 'Doing|Write', 'Done|Paint'])
  // Undo takes back one step.
  await page.keyboard.press('ControlOrMeta+z')
  expect(await titles(page)).toEqual(['To do|Read', 'Doing|Write/First line', 'Done|Paint'])
})

test('columns are dragged', async ({ page }) => {
  await start(page)
  await drag(page, 'Done', column(page, 0), 0.1, 0.5)
  expect(await titles(page)).toEqual(['Done', 'To do|Write/First line|Read', 'Doing|Paint'])
  await drag(page, 'Done', column(page, 2), 0.9, 0.5)
  expect(await titles(page)).toEqual(['To do|Write/First line|Read', 'Doing|Paint', 'Done'])
})

test('the keyboard moves cards and columns', async ({ page }) => {
  await start(page)
  await text(page, 'Write').click()
  await page.keyboard.press('Alt+Shift+ArrowRight')
  expect(await titles(page)).toEqual(['To do|Read', 'Doing|Paint|Write/First line', 'Done'])
  await page.keyboard.press('Alt+Shift+ArrowRight')
  await page.keyboard.press('Alt+Shift+ArrowRight')
  await page.keyboard.type('!')
  expect(await titles(page)).toEqual(['To do|Read', 'Doing|Paint', expect.stringMatching(/^Done\|.*!.*\/First line$/)])
  await text(page, 'Done').click()
  await page.keyboard.press('Alt+Shift+ArrowLeft')
  expect((await titles(page)).map(t => t.split('|')[0])).toEqual(['To do', 'Done', 'Doing'])
  await page.keyboard.press('Alt+Shift+ArrowLeft')
  await page.keyboard.press('Alt+Shift+ArrowLeft')
  expect((await titles(page)).map(t => t.split('|')[0])).toEqual(['Done', 'To do', 'Doing'])
})

test('a column can be a mirror', async ({ page }) => {
  await start(page)
  await page.locator('.addcolumn').click()
  await page.keyboard.type('((Doing')
  await page.keyboard.press('Enter')
  await expect(page.locator('.column')).toHaveCount(4)
  await expect(column(page, 3).locator('.card')).toHaveCount(1)
  await column(page, 3).locator('.addcard').click()
  await page.keyboard.type('New')
  expect(await titles(page)).toEqual(['To do|Write/First line|Read', 'Doing|Paint|New', 'Done', 'Doing|Paint|New'])
  await text(page, 'Read').click()
  await page.keyboard.press('Alt+Shift+ArrowRight')
  expect(await titles(page)).toEqual(['To do|Write/First line', 'Doing|Paint|New|Read', 'Done', 'Doing|Paint|New|Read'])
})

// Phones: small screens and fingers. They run in Chrome with the size and touch
// of a phone, so there is no real keyboard on the screen.
import { devices } from '@playwright/test'
import { test, expect } from './page.js'

const list = 'Shopping\n\tMilk\n\tBread\nGarden\n\tDig the beds\n\tPlant bulbs'
const row = (page, text) => page.locator('#outline .row').filter({ has: page.locator('.text').getByText(text, { exact: true }) })
const texts = page => page.$$eval('#outline .row', all => all.map(r => '  '.repeat(r.getAttribute('aria-level') - 1) + r.querySelector('.text').textContent))
const button = (page, name) => page.getByRole('button', { name, exact: true })
const item = (page, name) => page.getByRole('menuitem', { name })

/** One finger, in steps. */
async function finger(page) {
  const c = await page.context().newCDPSession(page)
  const send = (type, x, y) => c.send('Input.dispatchTouchEvent', { type, touchPoints: type === 'touchEnd' ? [] : [{ x, y }] })
  return { down: (x, y) => send('touchStart', x, y), move: (x, y) => send('touchMove', x, y), up: () => send('touchEnd') }
}
const middle = async at => { const b = await at.boundingBox(); return [b.x + b.width / 2, b.y + b.height / 2] }
/** Nothing is wider than the screen. */
const fits = page => expect.poll(() => page.evaluate(() => {
  const wide = [...document.querySelectorAll('body *')].filter(e => { const r = e.getBoundingClientRect(); return r.width && r.right > innerWidth + 1 && !e.closest('#crumbs') })
  return [document.documentElement.scrollWidth > innerWidth, ...wide.map(e => e.id || e.className)]
})).toEqual([false])

for (const name of ['Pixel 7', 'iPhone 15']) {
  test.describe(name, () => {
    const { defaultBrowserType, ...phone } = devices[name]
    test.use(phone)
    test.beforeEach(async ({ page }) => {
      page.on('pageerror', e => { throw e })
      await page.goto('/')
      await page.locator('#outline .text').first().tap()
      await page.evaluate(text => {
        const d = new DataTransfer()
        d.setData('text/plain', text)
        document.activeElement.dispatchEvent(new ClipboardEvent('paste', { clipboardData: d, bubbles: true, cancelable: true }))
      }, list)
      await expect(row(page, 'Milk')).toBeVisible()
    })

    test('writing, the toolbar and the menu of an item', async ({ page }) => {
      await row(page, 'Bread').locator('.text').tap()
      const bar = page.getByRole('toolbar', { name: 'Edit item' })
      await expect(bar).toBeInViewport({ ratio: 1 })
      await page.keyboard.press('End')
      await page.keyboard.type(' and butter')
      await button(page, 'Indent').tap()
      expect((await texts(page)).slice(0, 3)).toEqual(['Shopping', '  Milk', '    Bread and butter'])
      await button(page, 'Outdent').tap()
      await button(page, 'Complete').tap()
      await expect(row(page, 'Bread and butter')).toHaveClass(/done/)
      await button(page, 'Undo').tap()
      await bar.getByRole('button', { name: 'Item menu' }).tap()
      await fits(page)
      await expect(page.locator('#menu kbd').first()).toBeHidden()
      await item(page, 'Duplicate').tap()
      expect((await texts(page)).filter(t => t === '  Bread and butter').length).toBe(2)
      await fits(page)
    })

    test('larger and smaller text', async ({ page }) => {
      const high = () => row(page, 'Milk').evaluate(e => e.getBoundingClientRect().height)
      expect(await high()).toBe(44)
      await button(page, 'Menu').tap()
      for (let i = 0; i < 2; i++) await button(page, 'Smaller text').tap()
      // There is still room for a finger.
      expect(await high()).toBeCloseTo(44)
      for (let i = 0; i < 7; i++) await button(page, 'Larger text').tap()
      await expect(page.locator('#menu .size')).toContainText('200%')
      expect(await high()).toBeGreaterThan(60)
      await fits(page)
    })

    test('a finger on a bullet: a tap, a rest and a move', async ({ page }) => {
      const hand = await finger(page)
      await hand.down(...await middle(row(page, 'Milk').locator('.handle')))
      await expect(item(page, 'Duplicate')).toBeVisible()
      await hand.up()
      await expect(page.locator('#title')).toBeHidden()
      await expect(item(page, 'Duplicate')).toBeVisible()
      await item(page, 'Delete').tap()
      expect((await texts(page)).slice(0, 2)).toEqual(['Shopping', '  Bread'])

      const [x, y] = await middle(row(page, 'Bread').locator('.handle')), b = await row(page, 'Plant bulbs').boundingBox()
      await hand.down(x, y)
      for (const part of [0.1, 0.5, 1]) await hand.move(x, y + (b.y + b.height - 6 - y) * part)
      await expect(page.locator('#drop')).toBeVisible()
      await hand.up()
      await expect.poll(() => texts(page)).toEqual(['Shopping', 'Garden', '  Dig the beds', '  Plant bulbs', '  Bread'])
      await expect(page.locator('#menu')).toBeHidden()

      await row(page, 'Garden').locator('.handle').tap()
      await expect(page.locator('#title')).toHaveText('Garden')
    })

    test('the search covers the bar', async ({ page }) => {
      await expect(page.locator('#search')).toBeHidden()
      await button(page, 'Search').tap()
      await expect(page.locator('#search')).toBeFocused()
      expect((await page.locator('#search').boundingBox()).width).toBeGreaterThan(page.viewportSize().width * 0.7)
      await page.keyboard.type('bulbs')
      await expect.poll(() => texts(page)).toEqual(['Garden', '  Plant bulbs'])
      await fits(page)
      await row(page, 'Plant bulbs').locator('.text').tap()
      await expect(page.locator('#search')).toBeVisible()
      await button(page, 'Close the search').tap()
      await expect(page.locator('#search')).toBeHidden()
      await expect.poll(async () => (await texts(page)).length).toBe(6)
      await expect(button(page, 'Menu')).toBeVisible()
    })

    test('the calendar and the time pane come up from the bottom', async ({ page }) => {
      const height = page.viewportSize().height
      for (const [name, id] of [['Calendar', '#calendar'], ['Time tracking', '#pane']]) {
        const top = (await row(page, 'Shopping').boundingBox()).y
        await button(page, name).tap()
        const box = await page.locator(id).boundingBox()
        expect(Math.round(box.y + box.height)).toBe(height)
        expect(box.height / height).toBeGreaterThan(0.6)
        expect(box.height / height).toBeLessThan(0.7)
        expect((await row(page, 'Shopping').boundingBox()).y).toBe(top)
        await fits(page)
        const [x, y] = await middle(row(page, 'Milk'))
        await page.touchscreen.tap(x, y)
        await expect(page.locator(id)).toBeHidden()
        await expect(page.locator('#outline .text:focus')).toHaveCount(0)
        await button(page, name).tap()
        await expect(page.locator(id)).toBeVisible()
        await button(page, name).tap()
        await expect(page.locator(id)).toBeHidden()
      }
      // Going to a day shows it.
      await button(page, 'Calendar').tap()
      await button(page, 'Write on this day').tap()
      await expect(page.locator('#calendar')).toBeHidden()
      await expect(page.locator('#title')).toBeVisible()
    })

    test('there is room for a finger', async ({ page }) => {
      const small = selector => page.$$eval(selector, all => all.filter(e => e.offsetParent && !e.disabled).map(e => [e.ariaLabel || e.textContent, e.getBoundingClientRect().height]).filter(([, h]) => h < 43.5))
      expect(await small('#bar button, #outline .row, #add')).toEqual([])
      await button(page, 'Menu').tap()
      expect(await small('#menu button, #menu a')).toEqual([])
      await expect(item(page, 'Release notes')).toHaveText(/\d+\.\d+\.\d+/)
      await page.keyboard.press('Escape')
      await button(page, 'Time tracking').tap()
      expect(await small('#pane button')).toEqual([])
      await button(page, 'Time tracking').tap()
      await button(page, 'Calendar').tap()
      expect(await small('#calendar button')).toEqual([])
    })

    test('the toolbar is above the keyboard', async ({ page }) => {
      // Safari puts the keyboard over the page, and tells only its visual viewport.
      await row(page, 'Bread').locator('.text').tap()
      await page.evaluate(() => {
        const height = innerHeight - 300
        Object.defineProperty(visualViewport, 'height', { get: () => height, configurable: true })
        visualViewport.dispatchEvent(new Event('resize'))
      })
      const box = await page.locator('#touchbar').boundingBox()
      expect(Math.round(box.y + box.height)).toBe(page.viewportSize().height - 300)
    })
  })
}

import { test, expect } from './page.js'
import { read } from '../scripts/releases.mjs'

const releases = read(), { version, notes } = releases[0]

test('the version is next to the logo, and opens the release notes', async ({ page }) => {
  await page.goto('/')
  const button = page.locator('#crumbs').getByRole('button', { name: `Version ${version}` })
  await expect(button).toHaveText(version + 'beta')
  await button.click()
  const dialog = page.getByRole('dialog')
  await expect(dialog.getByRole('heading', { level: 2 })).toHaveText('Release notes')
  await expect(dialog.getByRole('heading', { level: 3 })).toHaveCount(releases.length)
  await expect(dialog.getByRole('heading', { level: 3 }).first()).toContainText(version)
  await expect(dialog.getByRole('listitem').first()).toHaveText(notes[0])
  await expect(dialog.getByRole('listitem').first()).toBeInViewport()
  await expect(dialog.getByRole('button', { name: 'Close' })).toBeInViewport()
  await dialog.getByRole('button', { name: 'Close' }).click()
  await page.getByRole('button', { name: 'Menu', exact: true }).click()
  await page.getByRole('menuitem', { name: 'Release notes' }).click()
  await expect(dialog).toBeVisible()
})

test('on a phone the version leaves room for the path of an item', async ({ page }) => {
  await page.setViewportSize({ width: 360, height: 700 })
  await page.goto('/')
  const button = page.locator('#crumbs .version')
  await expect(button).toBeInViewport({ ratio: 1 })
  await expect(button.getByText('beta')).toBeVisible()
  await expect(button.getByText(version)).toBeHidden()
  await page.locator('.handle').first().click()
  await expect(page.locator('#title')).toBeVisible()
  await expect(button).toBeHidden()
})

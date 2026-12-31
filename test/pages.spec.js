import { test, expect } from './page.js'

test('the menu leads to the privacy policy, and that to the page about the app', async ({ page, context }) => {
  await page.goto('/')
  await page.getByRole('button', { name: 'Menu', exact: true }).click()
  const opened = context.waitForEvent('page')
  await page.getByRole('menuitem', { name: 'Privacy policy' }).click()
  const policy = await opened
  await expect(policy.getByRole('heading', { level: 1 })).toHaveText('Privacy policy')
  await policy.getByRole('link', { name: 'Read more about this' }).click()
  await expect(policy.getByRole('heading', { name: 'No warranty' })).toBeInViewport()
  await expect(policy.getByText('you can lose data')).toBeVisible()
  await policy.goBack()
  await policy.getByRole('link', { name: 'Bulletproof', exact: true }).click()
  await expect(policy.getByRole('heading', { level: 1 })).toHaveAccessibleName('Bulletproof')
  await expect(policy.getByRole('link', { name: 'Privacy policy' })).toHaveAttribute('href', 'privacy.html')
  await policy.getByRole('link', { name: 'Open Bulletproof' }).click()
  await expect(policy.locator('#outline')).toBeVisible()
})

test('nothing is loaded from other sites, and no cookies are set', async ({ page, context, baseURL }) => {
  const others = []
  context.on('request', r => { if (!r.url().startsWith(baseURL)) others.push(r.url()) })
  for (const path of ['/', '/about.html', '/privacy.html']) await page.goto(path, { waitUntil: 'networkidle' })
  expect(others).toEqual([])
  expect(await context.cookies()).toEqual([])
})

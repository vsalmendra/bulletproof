// The browser tests' page. The outline is read from the database when the page
// opens, so opening it includes waiting until it is drawn.
import { test as base, expect } from '@playwright/test'

export function wait(page) {
  for (const name of ['goto', 'reload']) {
    const plain = page[name].bind(page)
    page[name] = async (...args) => {
      const r = await plain(...args)
      if (new URL(page.url()).pathname === '/') await expect(page.locator('#outline .row, #title .text:visible').first()).toBeAttached()
      return r
    }
  }
  return page
}

/** Makes the page start as if its outline had been connected to Google Drive
    before, and the approval had ended. Without that it cannot be changed. */
export const connected = context => context.addInitScript(() => {
  // A browser that blocks pop-ups, so nothing goes to Google.
  window.google = { accounts: { oauth2: { initTokenClient: c => ({ requestAccessToken() { c.error_callback({ type: 'popup_failed_to_open' }) } }) } } }
  if (location.hostname !== 'localhost' || localStorage.getItem('bulletproof.outlines')) return
  localStorage.setItem('bulletproof.outlines', JSON.stringify([{ id: '', name: 'My outline', account: 'someone@example.com', folder: 'none', main: true }]))
  localStorage.setItem('bulletproof.sync', JSON.stringify({ at: 1 }))
  localStorage.setItem('bulletproof.later', '1e15') // no reminder to reconnect
})

export const test = base.extend({
  context: async ({ context }, use) => {
    await connected(context)
    const plain = context.newPage.bind(context)
    context.newPage = async () => wait(await plain())
    await use(context)
  },
})
export { expect }

/** All entries in the database. */
export const entries = (page, name = 'bulletproof') => page.evaluate(async name => {
  const done = r => new Promise((yes, no) => { r.onsuccess = () => yes(r.result); r.onerror = () => no(r.error) })
  const db = await done(indexedDB.open(name, 1))
  const t = db.transaction(['changes', 'checkpoints'])
  const r = { changes: await done(t.objectStore('changes').getAll()), checkpoints: await done(t.objectStore('checkpoints').getAll()) }
  db.close()
  return r
}, name)

/** The newest version of each bullet that is stored, by its name. */
export async function stored(page, name) {
  const { changes, checkpoints } = await entries(page, name), r = {}
  for (const v of [...checkpoints, ...changes].flatMap(c => c.versions)) {
    const had = r[v.id]
    if (!had || v.n > had.n || (v.n === had.n && v.tab > had.tab)) r[v.id] = v
  }
  return r
}

/** Goes back to how older versions stored the outline: as one text. */
export async function makeOlder(page) {
  await page.goto('about:blank')
  await page.goto('/LICENSE.txt')
  const versions = Object.values(await stored(page))
  await page.evaluate(async versions => {
    const core = await import('/core.js'), log = await import('/log.js')
    versions.sort((a, b) => a.id[0] - b.id[0] || a.id[1] - b.id[1])
    let all = log.receive(log.start(1), log.read(versions))
    // What the page noted when it was closed.
    for (const k of Object.keys(localStorage)) {
      if (!k.startsWith('bulletproof.tail.')) continue
      for (const v of JSON.parse(localStorage.getItem(k))) all = log.receive(all, log.read(v))
      localStorage.removeItem(k)
    }
    const { items } = log.open(all)
    localStorage.setItem('bulletproof.outline', core.save(core.fromItems(items)))
    localStorage.removeItem('bulletproof.moved')
    // What a page that was closed could not store in time. Older versions had nothing like it.
    for (const key of Object.keys(localStorage)) if (key.startsWith('bulletproof.tail.')) localStorage.removeItem(key)
    await new Promise((yes, no) => { const r = indexedDB.deleteDatabase('bulletproof'); r.onsuccess = yes; r.onerror = r.onblocked = no })
  }, versions)
}

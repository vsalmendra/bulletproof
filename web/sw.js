// The service worker: lets the app open without a connection. When there is
// one, opening the app always shows the newest version.
//
// It only answers for files of the app. Requests to Google never get here:
// they go to other sites, and are left to the browser.
import { fileOf, keep, kept, online } from './files.js'

const PATIENCE = 3000 // for a slow connection, before the kept version is shown

/** Page -> the version that it is made of, so that its files fit together. */
const versions = new Map()

let running = null
/** Keeps the version that is online. False if that cannot be done now. */
const renew = () => running ??= online().then(async v => {
  if (!v) return false
  await keep(v)
  return true
}).catch(() => false).finally(() => { running = null })

/** The name of a file of the app, or null for any other address. */
function nameOf(url) {
  const { origin, pathname } = new URL(url), scope = new URL(registration.scope)
  if (origin !== scope.origin || !pathname.startsWith(scope.pathname)) return null
  return pathname.slice(scope.pathname.length) || 'index.html'
}

async function openPage(e, name, renewed) {
  await Promise.race([renewed, new Promise(yes => setTimeout(yes, PATIENCE))])
  const v = await kept(), file = v && await fileOf(v, name)
  if (!file) return fetch(e.request)
  versions.set(e.resultingClientId, v)
  if (versions.size > 50) versions.delete(versions.keys().next().value)
  return file
}

async function openFile(e, name) {
  const v = versions.get(e.clientId) ?? await kept()
  return v && await fileOf(v, name) || fetch(e.request)
}

addEventListener('install', e => {
  skipWaiting()
  e.waitUntil(renew())
})
addEventListener('activate', e => e.waitUntil(clients.claim()))
// A click on a reminder shows its item in the page that is open.
addEventListener('notificationclick', e => {
  e.notification.close()
  e.waitUntil(clients.matchAll({ type: 'window' }).then(async found => {
    const all = found.filter(c => c.frameType !== 'nested')
    const page = all.find(c => c.visibilityState === 'visible') ?? all[0]
    if (!page) return clients.openWindow('./')
    page.postMessage({ reminder: e.notification.tag })
    await page.focus()
  }))
})
addEventListener('fetch', e => {
  const { method, mode, cache, url } = e.request, name = nameOf(url)
  if (method !== 'GET' || name === null) return
  if (mode === 'navigate') {
    const renewed = renew()
    e.waitUntil(renewed) // goes on after the page is shown
    e.respondWith(openPage(e, name, renewed))
  } else if (name !== 'version.json' && cache !== 'no-store' && cache !== 'reload' && cache !== 'no-cache') {
    e.respondWith(openFile(e, name))
  }
})

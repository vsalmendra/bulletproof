// Installing the app: a window and an icon of its own, and opening it without a
// connection.

let offer = null // the browser's question whether to install, kept for the menu
addEventListener('beforeinstallprompt', e => { e.preventDefault(); offer = e })
addEventListener('appinstalled', () => { offer = null })

/** Whether the browser would install the app now. Safari and Firefox never tell. */
export const canInstall = () => !!offer

/** Asks to install. This has to come from a click, and works once per offer. */
export function install() {
  const e = offer
  offer = null
  e?.prompt()
}

// Without the service worker the app works too, but needs a connection to open.
navigator.serviceWorker?.register('sw.js', { type: 'module', updateViaCache: 'none' }).catch(e => console.warn(e))

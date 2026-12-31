// Reminders of items that have a date and a time. There is no server that could
// send them, so they only come while the app is open somewhere. What came in the
// meantime is shown when it is opened again.
import * as core from './core.js'
import { fromDafny } from './core.js'
import { outlines } from './outlines.js'

const NOT = 'bulletproof.noreminders' // the user does not want notifications
const WEEK = 7 * 86400
const canAsk = () => 'Notification' in globalThis && Notification.permission === 'default'
const canTell = () => 'Notification' in globalThis && Notification.permission === 'granted'

/** `page` has `state`, `rows`, `shown`, `owner`, `wall()`, `sealed`, `notice()`,
    `clearNotice()` and `show(item)`. */
export function makeReminders(page) {
  const KEY = `bulletproof.reminded${outlines.mine ? `.${outlines.mine}` : ''}`
  const sent = new Map() // the tag of a notification -> its item
  let waiting = 0, minute = 0

  async function tell(tag, title, body) {
    try {
      const sw = navigator.serviceWorker?.controller && await navigator.serviceWorker.ready
      if (sw) return await sw.showNotification(title, { body, tag, icon: 'icon-180.png' })
      const n = new Notification(title, { body, tag, icon: 'icon-180.png' })
      n.onclick = () => { focus(); open(tag); n.close() }
    } catch (e) { console.warn(e) }
  }
  function open(tag) {
    const x = sent.has(tag) ? core.itemOf(page.state, sent.get(tag)) : null
    page.clearNotice(tag)
    if (x) page.show(x)
  }
  navigator.serviceWorker?.addEventListener('message', e => { if (e.data?.reminder) open(e.data.reminder) })

  function ring({ id, at }, now) {
    const x = core.itemOf(page.state, id)
    if (!x) return
    const tag = `reminder-${id}-${at}`, name = fromDafny(x.text).trim(), day = core.dayText(at) === core.dayText(now) ? '' : `${core.dayText(at)}, `
    sent.set(tag, id)
    page.notice(tag, `Reminder for ${day}${core.clockText(at)}: ${name}`, [['Show', () => open(tag)], ['Close', () => {}]])
    // What is in an encrypted outline should not be on the lock screen.
    if (canTell() && now - at < 600) tell(tag, page.sealed ? 'Reminder' : name, page.sealed ? 'Open Bulletproof to see it.' : core.clockText(at))
  }

  /** Marks the items on the page that have a reminder to come. */
  function mark() {
    const next = core.due(page.state, page.wall(), core.NEVER), ids = new Set(next.map(m => m.id))
    for (const [id, row] of page.rows) row.toggleAttribute('data-rings', ids.has(id))
    let not = false
    try { not = !!localStorage.getItem(NOT) } catch { /* it asks again */ }
    if (!next.length || !canAsk() || not || !page.owner) return page.clearNotice('remind')
    page.notice('remind', 'Show a notification when it is time for a reminder? It comes only while the app is open.', [
      ['Allow', () => Notification.requestPermission().catch(console.warn)],
      ['Not now', () => { try { localStorage.setItem(NOT, '1') } catch { /* it asks again */ } }]])
  }

  return {
    /** Draws soon, because looking for times should not hold up typing. */
    later() { clearTimeout(waiting); waiting = setTimeout(mark, 300) },
    /** Runs every second, and looks once a minute. */
    check() {
      const now = page.wall()
      if (!page.owner || Math.floor(now / 60) === minute) return
      minute = Math.floor(now / 60)
      let last = now
      try {
        last = Math.max(now - WEEK, Number(localStorage.getItem(KEY)) || now)
        localStorage.setItem(KEY, now)
      } catch { /* it reminds of nothing from before */ }
      const list = last < now ? core.due(page.state, last, now) : []
      for (const m of list.slice(-5)) ring(m, now)
      if (list.length) mark()
    },
  }
}

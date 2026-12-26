// What the user sees of encryption: opening an outline, turning encryption on
// and off, and changing the password. How it works is in vault.js, journal.js
// and sync.js.
import { $, el } from './dom.js'
import { outlines } from './outlines.js'
import { grade, keys, makeLock, makeVault, newCode, newVault, openLocks } from './vault.js'

/** Whether to offer encryption. It is not ready for everyone yet: an outline
    that is encrypted already always works. */
export const offered = () => { try { return localStorage.getItem('bulletproof.try') === 'encryption' } catch { return false } }

const field = (label, input) => el('label', { className: 'field' }, el('span', { textContent: label }), input)
const secret = (label, autocomplete) => el('input', { type: 'password', autocomplete, ariaLabel: label })
const problem = () => { const p = el('p', { className: 'warning', hidden: true }); p.setAttribute('role', 'alert'); return p }
const tell = (p, text) => { p.textContent = text; p.hidden = !text }

/** A form that asks for the password. `done(key)` is called with the key. */
function form(about, done, label = 'Unlock') {
  const input = secret('Password or recovery code', 'current-password'), wrong = problem()
  const button = el('button', { type: 'submit', className: 'main', textContent: label })
  const f = el('form', {}, field('Password or recovery code', input), wrong, el('div', { className: 'actions' }, button))
  f.onsubmit = async e => {
    e.preventDefault()
    if (button.disabled || !input.value) return
    button.disabled = true
    button.textContent = 'Checking…'
    tell(wrong, '')
    try {
      const key = await openLocks(about, input.value)
      if (key) return await done(key)
      tell(wrong, 'This is not the password or the recovery code of this outline.')
      input.select()
    } catch (e) {
      if (!e.kind) console.error(e)
      tell(wrong, e.message)
    } finally { button.disabled = false; button.textContent = label }
  }
  return { f, input }
}

/** The page before an encrypted outline is open. Gives the key. */
export function askKey(about) {
  return new Promise(yes => {
    const gate = $('gate'), page = [...document.querySelectorAll('#bar, #outline, #add, #touchbar')]
    const show = on => {
      gate.hidden = !on
      document.body.classList.toggle('locked', on)
      for (const x of page) x.inert = on
    }
    const { f, input } = form(about, key => { show(false); gate.replaceChildren(); yes(key) })
    const rest = outlines.all.filter(e => e.id !== outlines.mine)
    gate.replaceChildren(el('h1', { textContent: `“${outlines.current?.name}” is locked` }),
      el('p', { textContent: 'It is encrypted. The app asks once each time you open it.' }), f,
      ...rest.length ? [el('p', { className: 'links' }, 'Open another outline: ', ...rest.map(e =>
        el('button', { type: 'button', textContent: e.name, onclick: () => { outlines.open(e.id); location.reload() } })))] : [])
    show(true)
    input.focus()
  })
}

/** `page` has `ask`, `download`, `lock()` and `convert()`. */
export function makeLocking(page, drive) {
  const { ask } = page
  const close = [['Close', null, true]]
  let working = false

  /** A dialog that stays while something is done. */
  async function busy(title, f) {
    const d = $('dialog'), stay = e => e.preventDefault()
    ask(title, el('p', { textContent: 'This can take a minute. Keep this page open.' }), [])
    d.addEventListener('cancel', stay)
    working = true
    try { return await f() } finally {
      working = false
      d.removeEventListener('cancel', stay)
      d.close()
    }
  }
  const failed = e => {
    if (!e.kind) console.error(e)
    ask('That did not work', el('p', { textContent: `${e.message} Your outline is still here, and nothing was lost.` }), close)
  }

  /** Asks for a new password, twice. `done(password)` gets it. */
  function askNew(title, text, label, done) {
    const one = secret('New password', 'new-password'), two = secret('The same again', 'new-password'), wrong = problem()
    const meter = el('meter', { min: 0, max: 3, value: 0, ariaLabel: 'Strength' }), word = el('span', { className: 'strength' })
    one.oninput = () => {
      meter.value = grade(one.value)
      word.textContent = !one.value ? '' : [one.value.length < 12 ? 'At least 12 characters' : 'Too easy to guess', 'Weak', 'Good', 'Strong'][meter.value]
    }
    ask(title, el('div', {}, ...text.map(t => el('p', { textContent: t })), field('New password', one),
      el('p', { className: 'meter' }, meter, word), field('The same again', two), wrong), [['Cancel'], [label, () => {}, true]])
    const main = $('dialog').querySelector('.main')
    main.onclick = () => {
      if (!grade(one.value)) return tell(wrong, 'Choose a longer password that is harder to guess, such as a few words that have nothing to do with each other.')
      if (one.value !== two.value) return tell(wrong, 'The two passwords are not the same.')
      $('dialog').close()
      done(one.value)
    }
    for (const x of [one, two]) x.onkeydown = e => { if (e.key === 'Enter' && !e.isComposing) { e.preventDefault(); main.click() } }
    one.focus()
  }

  function showCode(code, done) {
    const saved = el('input', { type: 'checkbox' })
    ask('Your recovery code', el('div', {},
      el('p', { textContent: 'It opens the outline if you forget the password. It is shown only now. Print it, or keep it in a password manager.' }),
      el('p', { className: 'code', textContent: code }),
      el('p', { className: 'warning', textContent: 'Without the password and this code, the outline is lost for good. Nobody can reset it.' }),
      el('label', {}, saved, ' I have saved the code')),
    [['Cancel'], ['Encrypt now', done, true]])
    const main = $('dialog').querySelector('.main')
    main.disabled = true
    saved.onchange = () => { main.disabled = !saved.checked }
  }

  function turnOn() {
    ask('Encrypt this outline?', el('div', {},
      el('p', { textContent: 'Only someone with the password can read it then, in this browser and on Google Drive. Google can still see the name of the outline, and the number, size and time of changes.' }),
      el('p', { textContent: 'The readable files on Google Drive are deleted for good, after the encrypted copy was checked. If you put files of your own in that folder, take them out first. Backups that you downloaded stay readable.' }),
      el('p', { className: 'warning', textContent: 'If you lose both the password and the recovery code, the outline is lost for good. Download a backup first.' })),
    [['Cancel'], ['Download backup', () => { page.download(); turnOn() }], ['Go on', () => askNew('Choose a password', ['It is for this outline only.'], 'Go on', password => {
      const code = newCode()
      showCode(code, () => busy('Encrypting…', async () => drive.move(await newVault(password, code))).then(() =>
        ask('This outline is encrypted', el('p', { textContent: 'Other devices ask for the password when they get to it.' }), close), failed))
    }), true]])
  }

  /** Asks for the password before something that needs it. */
  function confirm(title, text, label, done) {
    const { f, input } = form(drive.about, () => { $('dialog').close(); done() }, label)
    ask(title, el('div', {}, el('p', { textContent: text }), f), [['Cancel']])
    input.focus()
  }

  function changePassword() {
    confirm('Change the password', 'The recovery code works here too.', 'Go on', () =>
      askNew('Choose a new password', ['The recovery code stays the same.'], 'Change', password => busy('Changing the password…', () => drive.changeLocks(async locks => {
        const { id } = drive.about
        return [...locks.filter(l => l.kind !== 'password'), await makeLock(id, keys.of(id), 'password', password)]
      })).then(() => ask('The password is changed', el('p', { textContent: 'Other devices take the old one until they reach Google Drive.' }), close), failed)))
  }
  function turnOff() {
    confirm('Turn off encryption?', 'The outline is stored in readable form then, here and on Google Drive.', 'Turn off', () =>
      busy('Turning off encryption…', () => drive.move(null)).catch(failed))
  }

  return {
    /** Whether a dialog only waits. What other devices wrote can be shown then. */
    get working() { return working },
    /** What the menu offers. */
    menu: () => drive.sealed ? [
      { label: 'Lock', act: page.lock },
      { label: 'Change password…', act: changePassword },
      { label: 'Turn off encryption…', act: turnOff },
    ] : offered() ? [{ label: 'Encrypt this outline…', act: turnOn }] : [],
    /** Another device encrypted the outline, or the reverse. */
    async unlock() {
      const about = await drive.locks()
      const { f, input } = form(about, async key => {
        await page.convert(makeVault(about, key), null)
        $('dialog').close()
        drive.sync()
      })
      ask('Unlock this outline', el('div', {}, el('p', { textContent: 'It was encrypted on another device. The copy in this browser gets encrypted too.' }), f), [['Cancel']])
      input.focus()
    },
    acceptReadable() {
      confirm('Go on without encryption?', 'The folder on Google Drive says that encryption was turned off on another device. If you did not do that, choose Cancel. If you go on, the outline is stored in readable form.', 'Go on', async () => {
        try { await page.convert(null, null); drive.sync() } catch (e) { failed(e) }
      })
    },
  }
}

// What the user sees of encryption: opening an outline, turning encryption on
// and off, changing the password, and passkeys. How it works is in vault.js,
// passkey.js, journal.js and sync.js.
import { $, el } from './dom.js'
import { lockDue, looser } from './core.js'
import { outlines } from './outlines.js'
import { atSide } from './side.js'
import { canUsePasskeys, forget, makePasskey, usePasskey } from './passkey.js'
import { aboutOf } from './sync.js'
import { addPasskey, grade, keys, makeLock, makeVault, newCode, newVault, openBackup, openLocks, openWithPasskey, passkeysOf, removePasskey, setPassword } from './vault.js'

/** Whether to offer encryption. It is not ready for everyone yet: an outline
    that is encrypted already always works. Opening the page once with
    `?try=encryption` offers it in that browser. */
if (new URLSearchParams(location.search).get('try') === 'encryption') {
  try { localStorage.setItem('bulletproof.try', 'encryption') } catch { /* it is not offered */ }
  history.replaceState(history.state, '', location.pathname)
}
export const offered = () => { try { return localStorage.getItem('bulletproof.try') === 'encryption' } catch { return false } }

const field = (label, input) => el('label', { className: 'field' }, el('span', { textContent: label }), input)
const secret = (label, autocomplete) => el('input', { type: 'password', autocomplete, ariaLabel: label })
const problem = () => { const p = el('p', { className: 'warning', hidden: true }); p.setAttribute('role', 'alert'); return p }
const tell = (p, text) => { p.textContent = text; p.hidden = !text }

const usable = await canUsePasskeys()
const NO_PASSKEY = 'bulletproof.nopasskey' // the user does not want to be asked
let typed = false // whether the password was needed to open the outline

/** The outlines in the list that are not open, with what is stored here about
    their encryption. */
async function otherVaults() {
  const all = await Promise.all(outlines.all.filter(e => e.id !== outlines.mine).map(e => aboutOf(e.id).catch(e => { console.error(e); return null })))
  return all.filter(Boolean)
}
/** One touch opens all outlines that the passkey was added to. */
async function openOthers(passkey) {
  for (const about of await otherVaults()) {
    const key = keys.of(about.id) ? null : await openWithPasskey(about, passkey)
    if (key) keys.hold(about.id, key)
  }
}

/** Asks for a passkey if there is one, or for the password. `done(key)` is
    called with the key, and the passkey if it was one. */
function form(about, done, label = 'Unlock') {
  const password = passwordForm(about, done, label), creds = passkeysOf(about).map(l => l.cred)
  if (!creds.length || !globalThis.PublicKeyCredential) return password
  const wrong = problem(), text = `${label} with a passkey`
  const button = el('button', { type: 'button', className: 'main', textContent: text })
  const other = el('button', { type: 'button', textContent: 'Use the password' })
  const both = el('div', {}, wrong, el('div', { className: 'actions' }, button, other), password.f)
  const showPassword = () => { password.f.hidden = false; other.hidden = true }
  password.f.hidden = true
  other.onclick = () => { showPassword(); password.input.focus() }
  button.onclick = async () => {
    button.disabled = true
    tell(wrong, '')
    try {
      const passkey = await usePasskey(creds), key = await openWithPasskey(about, passkey)
      if (key) {
        await openOthers(passkey).catch(console.error)
        return await done(key, passkey)
      }
      tell(wrong, 'This passkey does not open the outline. Use the password.')
      showPassword()
    } catch (e) {
      if (!e.kind) console.error(e)
      tell(wrong, e.message)
      showPassword()
    } finally { button.disabled = false }
  }
  return { f: both, input: button }
}

/** A form that asks for the password. `backup` is for one of a backup file. */
function passwordForm(about, done, label, backup = false) {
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
      if (key) { typed ||= !backup; return await done(key) }
      tell(wrong, backup ? 'This is not the password or the recovery code from when the backup was made.' : 'This is not the password or the recovery code of this outline.')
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

  /** Asks for a new password and shows a code. Then the outline is encrypted
      with a new key. */
  const encrypt = () => askNew('Choose a password', ['It is for this outline only.'], 'Go on', password => {
    const code = newCode()
    showCode(code, () => busy('Encrypting…', async () => drive.move(await newVault(password, code))).then(() =>
      ask('This outline is encrypted', el('p', { textContent: `Other devices ask for the password when they get to it.${usable ? ' With a passkey, your fingerprint, face or device PIN opens it, and you type the password less often.' : ''}` }),
        usable ? [['Close'], ['Use a passkey next time', startPasskey, true]] : close), failed))
  })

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
      el('p', { textContent: 'Only someone with the password can read it then, in this browser and on Google Drive. Google can still see the name of the outline, unless you hide it in the menu afterwards, and the number, size and time of changes.' }),
      el('p', { textContent: 'The readable files on Google Drive are deleted for good, after the encrypted copy was checked. If you put files of your own in that folder, take them out first. Backups that you downloaded stay readable.' }),
      el('p', { className: 'warning', textContent: 'If you lose both the password and the recovery code, the outline is lost for good. Download a backup first.' })),
    [['Cancel'], ['Download backup', () => { page.download(); turnOn() }], ['Go on', encrypt, true]])
  }

  /** Asks for the password or a passkey before something that needs it. */
  function confirm(title, text, label, done, about = drive.about) {
    const { f, input } = form(about, (_, passkey) => { $('dialog').close(); done(passkey) }, label)
    ask(title, el('div', {}, el('p', { textContent: text }), f), [['Cancel']])
    input.focus()
  }

  /** Asks who it is before encrypted outlines are written in readable form.
      `list` has the name of each and what is known about its encryption. A
      passkey that opens several is asked for once. */
  function confirmReadable(list, done, cancel) {
    const next = async (i, passkey) => {
      while (passkey && i < list.length && await openWithPasskey(list[i].about, passkey)) i++
      if (i === list.length) return done()
      confirm('Is this outline yours?', `The file has everything in “${list[i].name}” in readable form.`, 'Go on', passkey => next(i + 1, passkey).catch(failed), list[i].about)
      if (cancel) $('dialog').querySelector('.actions:last-child button').addEventListener('click', cancel)
    }
    return next(0, null)
  }

  function changePassword() {
    confirm('Change the password', 'The recovery code works here too, in place of the password.', 'Go on', () =>
      askNew('Choose a new password', ['The recovery code and your passkeys stay the same.'], 'Change', password => busy('Changing the password…', () => drive.changeLocks(async locks => {
        const { id } = drive.about
        return setPassword(locks, await makeLock(id, keys.of(id), 'password', password))
      })).then(() => ask('The password is changed', el('p', { textContent: 'Other devices take the old one until they reach Google Drive. Encrypted backups that you downloaded before still open with the old one.' }), close), failed)))
  }

  // ----- Passkeys -----

  const onPage = /iPhone/.test(navigator.userAgent) ? 'iPhone' : /iPad/.test(navigator.userAgent) ? 'iPad' : /Android/.test(navigator.userAgent) ? 'Android'
    : /Mac/.test(navigator.platform) ? 'Mac' : /Win/.test(navigator.platform) ? 'Windows' : 'this device'
  const day = at => new Date(at).toLocaleDateString('en', { year: 'numeric', month: 'long', day: 'numeric' })
  const notPasskey = e => {
    if (!e.kind) console.error(e)
    ask(e.kind === 'cancelled' ? 'No passkey was added' : 'That did not work', el('p', { textContent: e.kind === 'cancelled' ? 'Nothing was changed. You can add one from the menu at any time.' : e.message }), close)
  }

  /** Adds a passkey to the outline that is open. */
  async function startPasskey() {
    const mine = passkeysOf(drive.about).map(l => l.cred)
    const another = (await otherVaults().catch(() => [])).some(v => passkeysOf(v).some(l => !mine.includes(l.cred)))
    /** Stores a lock for it, after checking that it opens the key. `first` is
        the secret that it gave when it was made, if it did. */
    async function add({ cred, secret }, first) {
      const { id } = drive.about, key = keys.of(id)
      const lock = await makeLock(id, key, 'passkey', first ?? secret, { cred, name: onPage, at: Date.now() })
      if (!await openWithPasskey({ id, locks: [lock] }, { cred, secret })) throw Object.assign(new Error('This passkey did not give the same answer twice, so it cannot open an outline. The password still works.'), { kind: 'useless' })
      await busy('Adding the passkey…', () => drive.changeLocks(locks => addPasskey(locks, lock)))
      typed = false
      ask('The passkey works', el('p', { textContent: 'Next time it opens this outline. The password and the recovery code still work, so keep them: a passkey can get lost.' }), close)
    }
    const use = () => usePasskey([]).then(add).catch(notPasskey)
    const make = () => makePasskey(mine).then(made => ask('Now try it', el('p', { textContent: 'Not every device and password manager can do this. Use the new passkey once, to see that it opens the outline.' }), [
      ['Cancel'], ['Try the passkey', () => usePasskey([made.cred]).then(used => add(used, made.secret)).catch(e => {
        if (e.kind === 'useless') forget(made.cred)
        notPasskey(e)
      }), true]])).catch(notPasskey)
    ask('Use a passkey', el('div', {},
      el('p', { textContent: 'Your fingerprint, face or device PIN opens the outline then. It stays with your device, and the app never sees it.' }),
      el('p', { textContent: 'Keep it in Google Password Manager, Apple Passwords or 1Password. Others, such as Bitwarden, often cannot open an outline.' }),
      el('p', { textContent: 'If you made a passkey for another outline or on another device, use that one: one touch opens all outlines that it was added to.' })),
    [['Cancel'], ['Use one that I have', use, another], ['Make a passkey', make, !another]])
  }

  const addMore = () => confirm('Add a passkey', 'First show that this outline is yours.', 'Go on', startPasskey)
  function showPasskeys() {
    const all = passkeysOf(drive.about)
    if (!all.length) return addMore()
    ask('Passkeys', el('ul', { className: 'passkeys' }, ...all.map(l => {
      const text = `Added on ${l.name === 'this device' ? '' : `${l.name}, `}${day(l.at)}`
      return el('li', {}, el('span', { textContent: text }), el('button', { type: 'button', textContent: 'Remove', ariaLabel: `Remove: ${text}`, onclick: () => { $('dialog').close(); remove(l) } }))
    })), [...usable ? [['Add another', addMore]] : [], ...close])
  }
  const remove = lock => ask('Remove this passkey?', el('div', {},
    el('p', { textContent: 'It does not open this outline any more. The password and the recovery code still do. In your password manager the passkey stays until you delete it there.' }),
    el('p', { textContent: 'If someone else may have it, encrypt the outline again. That makes a new key, and an old copy of the files does not help them with what you write from then on.' })),
  [['Cancel'], ['Encrypt again…', () => confirm('Encrypt again', 'You choose a new password and get a new recovery code. All passkeys have to be added again.', 'Go on', encrypt)],
    ['Remove', () => confirm('Remove this passkey', 'First show that this outline is yours. Any way to open it works here, also the passkey that you remove.', 'Remove', () => busy('Removing the passkey…', () => drive.changeLocks(locks => removePasskey(locks, lock.id))).then(showLeft, failed)), true]])
  const showLeft = () => ask('The passkey is removed', el('p', { textContent: 'Other devices still take it until they reach Google Drive.' }), close)

  const hideName = on => busy('Changing the name on Google Drive…', () => drive.hideName(on)).then(() => on && ask('The name is hidden', el('p', { textContent: 'The folder on Google Drive has a neutral name now. A new device shows that one until you unlock the outline there. Google may still have the old name in the history of the folder.' }), close), failed)

  function turnOff() {
    confirm('Turn off encryption?', 'The outline is stored in readable form then, here and on Google Drive.', 'Turn off', () =>
      busy('Turning off encryption…', () => drive.move(null)).catch(failed))
  }

  // ----- Locking by itself -----

  const RULE = 'bulletproof.lock', USED = 'bulletproof.used'
  const rule = () => { try { return { after: 0, leaving: false, ...JSON.parse(localStorage.getItem(RULE)) } } catch { return { after: 0, leaving: false } } }
  let used = Date.now(), left = null, tried = false
  const use = () => { used = Date.now(); tried = false }
  for (const type of ['keydown', 'pointerdown', 'pointermove', 'wheel', 'scroll', 'used']) addEventListener(type, use, { capture: true, passive: true })
  /** Locks if it is time to. This runs every second. */
  function check() {
    if (atSide || tried || working || !drive.sealed) return
    const { after, leaving } = rule(), now = Date.now()
    if (!after && !leaving) return
    // Other tabs say here when they were used.
    let other = 0
    try {
      other = Math.min(Number(localStorage.getItem(USED)) || 0, now)
      if (used - other > 5000) localStorage.setItem(USED, used)
    } catch { /* then each tab counts by itself */ }
    if (!lockDue({ now, used: Math.max(used, other), left, after, leaving, timing: page.timing() })) return
    tried = true // once, if it cannot be locked now
    page.lock()
  }
  document.addEventListener('visibilitychange', () => {
    if (document.hidden) { left = Date.now(); setTimeout(check, 1600); return }
    check()
    left = null
    if (tried) return
    use()
    try { if (rule().leaving) localStorage.setItem(USED, used) } catch { /* see above */ }
  })
  function chooseRule() {
    const now = rule(), minutes = [[0, 'Never'], [1, 'After 1 minute'], [5, 'After 5 minutes'], [15, 'After 15 minutes'], [60, 'After 1 hour']]
    const after = el('select', { ariaLabel: 'Lock when it is not used' }, ...minutes.map(([m, textContent]) => el('option', { value: m * 60000, textContent, selected: m * 60000 === now.after })))
    const leaving = el('input', { type: 'checkbox', checked: now.leaving })
    ask('Lock by itself', el('div', {},
      field('When it is not used', after),
      el('label', { className: 'check' }, leaving, ' Also when I go to another app or tab'),
      el('p', { textContent: 'This is for all encrypted outlines in this browser. While a session or a task is running, the outline stays open, because locking would stop its time.' })),
    [['Cancel'], ['Save', () => {
      const next = { after: Number(after.value), leaving: leaving.checked }
      const save = () => { try { localStorage.setItem(RULE, JSON.stringify(next)) } catch (e) { failed(e) } }
      if (looser(now, next)) confirm('Lock less often', 'Outlines can stay open for longer then. First show that this outline is yours.', 'Save', save)
      else save()
    }, true]])
  }

  return {
    check,
    confirmReadable,
    /** Whether a dialog only waits. What other devices wrote can be shown then. */
    get working() { return working },
    /** What the menu offers. */
    menu: () => drive.sealed ? [
      { label: 'Lock', act: page.lock },
      { label: 'Lock by itself…', act: chooseRule },
      { label: 'Change password…', act: changePassword },
      ...usable || passkeysOf(drive.about).length ? [{ label: 'Passkeys…', act: showPasskeys }] : [],
      { label: 'Hide the name on Google Drive', checked: !!drive.about.name, act: () => hideName(!drive.about.name) },
      { label: 'Turn off encryption…', act: turnOff },
    ] : offered() ? [{ label: 'Encrypt this outline…', act: turnOn }] : [],
    /** Asks for the password of an encrypted backup. `done(text)` gets what is
        in it. */
    openBackup(file, name, done) {
      if (file.version !== 1 || !Array.isArray(file.locks)) return ask('This file cannot be restored', el('p', { textContent: 'It was made by a newer version of the app, or it is damaged. Your outline has not changed.' }), close)
      const { f, input } = passwordForm(file, key => { const text = openBackup(file, key); $('dialog').close(); done(text) }, 'Open', true)
      ask('This backup is encrypted', el('div', {}, el('p', { textContent: `“${name}” opens with the password that its outline had when the backup was made, or with the recovery code.` }), f), [['Cancel']])
      input.focus()
    },
    /** After the password was typed, offers a passkey for the next time. */
    offer() {
      if (!typed || !usable || !drive.sealed) return
      typed = false
      try { if (passkeysOf(drive.about).length || localStorage.getItem(NO_PASSKEY)) return } catch { return }
      page.notice('passkey', 'Open this outline with your fingerprint, face or device PIN next time?', [
        ['Use a passkey', startPasskey], ['Not now', () => { try { localStorage.setItem(NO_PASSKEY, '1') } catch { /* it asks again */ } }]])
    },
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

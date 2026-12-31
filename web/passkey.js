// Passkeys. A passkey gives a secret that is always the same (the PRF extension
// of WebAuthn), and that secret opens a locked copy of the key, see vault.js.
// The fingerprint, the face or the PIN stays with the device.
//
// The secret is the same for all outlines, so that one touch opens all those
// that the passkey was added to. Each gets a key of its own from it.
import { toBase64, fromBase64 } from './vault.js'

const random = n => crypto.getRandomValues(new Uint8Array(n))
const prf = { eval: { first: new TextEncoder().encode('bulletproof passkey 1') } }

class PasskeyError extends Error {
  constructor(kind, message) { super(message); this.kind = kind }
}
const secretOf = c => { const r = c.getClientExtensionResults().prf?.results?.first; return r ? new Uint8Array(r) : null }
/** What went wrong, with what helps to find out why. `step` is where. */
const useless = step => new PasskeyError('useless', `This passkey cannot open an outline. The device, browser or password manager that keeps it does not support that. Google Password Manager, Apple Passwords and 1Password are known to work, and Bitwarden often does not. You can make another passkey and choose one of them. Everything else stays as it was, and the password works. (Details: ${[step, keeper && `kept by ${keeper}`].filter(Boolean).join(', ')}.)`)
let keeper = '' // the number of the program that keeps the last passkey that was made
/** That number, from what the program says about itself. */
function keeperOf(c) {
  try {
    const hex = Array.from(new Uint8Array(c.response.getAuthenticatorData()).subarray(37, 53), b => b.toString(16).padStart(2, '0')).join('')
    return /^0*$/.test(hex) ? '' : hex.replace(/^(.{8})(.{4})(.{4})(.{4})(.{12})$/, '$1-$2-$3-$4-$5')
  } catch { return '' }
}

async function answer(what, step) {
  try {
    const c = await what
    if (c) return c
  } catch (e) {
    if (e.name === 'InvalidStateError') throw new PasskeyError('there', 'There is a passkey for this outline on this device already.')
    if (e.name !== 'NotAllowedError' && e.name !== 'AbortError') { console.error(e); throw useless(`${step}: ${e.name}`) }
  }
  throw new PasskeyError('cancelled', 'No passkey was used.')
}

/** Whether this browser may be able to use them. Some say so and cannot, which
    shows when a new passkey is tried. */
export async function canUsePasskeys() {
  if (!globalThis.PublicKeyCredential) return false
  try { return (await PublicKeyCredential.getClientCapabilities?.())?.['extension:prf'] !== false } catch { return true }
}

/** Makes a passkey. `not` are those that there should be only one of on a
    device. The secret is null if the browser only gives it when it is asked for
    the passkey. This has to come from a click, like `usePasskey`. */
export async function makePasskey(not) {
  const c = await answer(navigator.credentials.create({ publicKey: {
    rp: { name: 'Bulletproof' },
    // Another one with the same id would replace the first in a password manager.
    user: { id: random(16), name: 'Bulletproof', displayName: 'Bulletproof' },
    challenge: random(32), // nobody checks the answer: only the secret counts
    pubKeyCredParams: [-7, -257].map(alg => ({ type: 'public-key', alg })),
    authenticatorSelection: { residentKey: 'required', requireResidentKey: true, userVerification: 'required' },
    excludeCredentials: not.map(id => ({ type: 'public-key', id: fromBase64(id) })),
    extensions: { prf },
  } }), 'making it')
  keeper = keeperOf(c)
  // Some say here that they give no secret, and give one when they are asked.
  // The passkey is tried next, and that decides.
  made = c.getClientExtensionResults().prf?.enabled ?? null
  return { cred: toBase64(new Uint8Array(c.rawId)), secret: secretOf(c) }
}
let made = null // whether the last one that was made said that it gives a secret

/** Asks for one of these passkeys, or for any that is there if there are none.
    Gives its id and its secret. */
export async function usePasskey(ids) {
  const c = await answer(navigator.credentials.get({ publicKey: {
    challenge: random(32), userVerification: 'required',
    allowCredentials: ids.map(id => ({ type: 'public-key', id: fromBase64(id) })),
    extensions: { prf },
  } }), 'using it')
  const secret = secretOf(c)
  if (!secret) throw useless(`it gave no secret${made === null ? '' : `, after saying that it ${made ? 'does' : 'does not'}`}`)
  return { cred: toBase64(new Uint8Array(c.rawId)), secret }
}

/** Tells the password manager that a passkey is of no use, if it wants to know. */
export function forget(cred) {
  const credentialId = cred.replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '')
  try { PublicKeyCredential.signalUnknownCredential?.({ rpId: location.hostname, credentialId })?.catch(() => {}) } catch { /* it stays there */ }
}

// The ciphers, and the locked copies of a key. The proofs do not cover these.
import test from 'node:test'
import assert from 'node:assert/strict'
import { argon2id } from '../dist/noble-hashes-argon2.js'
import { xchacha20poly1305 } from '../dist/noble-ciphers-chacha.js'
import { addPasskey, findSealed, fromBase64, grade, isSealed, makeLock, makeVault, meet, newCode, newVault, nextStep, openBackup, openLocks, openWithPasskey, removePasskey, sealBackup, setPassword, toBase64 } from '../dist/vault.js'

const hex = b => Buffer.from(b).toString('hex')
const bytes = s => new Uint8Array(Buffer.from(s, 'hex'))

test('the libraries give the results of the standards', () => {
  // draft-irtf-cfrg-xchacha-03, A.3.1
  const sun = 'Ladies and Gentlemen of the class of \'99: If I could offer you only one tip for the future, sunscreen would be it.'
  const c = xchacha20poly1305(bytes('808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f'), bytes('404142434445464748494a4b4c4d4e4f5051525354555657'), bytes('50515253c0c1c2c3c4c5c6c7')).encrypt(new TextEncoder().encode(sun))
  assert.equal(hex(c.slice(0, 16)), 'bd6d179d3e83d43b9576579493c0e939')
  assert.equal(hex(c.slice(-16)), 'c0875924c1c7987947deafd8780acf49')
  // RFC 9106, 5.3
  const tag = argon2id(new Uint8Array(32).fill(1), new Uint8Array(16).fill(2), { t: 3, m: 32, p: 4, key: new Uint8Array(8).fill(3), personalization: new Uint8Array(12).fill(4), dkLen: 32 })
  assert.equal(hex(tag), '0d640df58d78766c08c037a34a8b53c9d01ef0452d75b65eb52520e96b01e659')
})

test('a vault opens with the password and the code, and with nothing else', async () => {
  const code = newCode(), v = await newVault('caf\u00e9 lantern bicycle', code), about = JSON.parse(JSON.stringify(v.about))
  assert.match(code, /^([0-9A-Z]{4}-){7}[0-9A-Z]{4}$/)
  assert.ok(!JSON.stringify(about).includes(toBase64(v.key)))
  assert.deepEqual(await openLocks(about, 'cafe\u0301 lantern bicycle'), v.key) // the same letters, typed in another way
  assert.deepEqual(await openLocks(about, code.toLowerCase().replaceAll('-', ' ')), v.key)
  assert.equal(await openLocks(about, 'cafe lantern bicycle'), null)
  assert.equal(await openLocks(about, newCode()), null)
  // A lock does not work for another vault.
  assert.equal(await openLocks({ ...about, id: 'other' }, code), null)
  const next = { ...about, locks: [await makeLock(about.id, v.key, 'password', 'another long password'), about.locks[1]] }
  assert.deepEqual(await openLocks(next, 'another long password'), v.key)
  assert.equal(await openLocks(next, 'caf\u00e9 lantern bicycle'), null)
})

test('what is sealed opens in its place only, and not if it was changed', () => {
  const key = crypto.getRandomValues(new Uint8Array(32)), v = makeVault({ id: 'x' }, key), value = [{ text: 'Grüße 🌱' }]
  const box = v.seal('change 1', value)
  assert.deepEqual(v.open('change 1', fromBase64(toBase64(box))), value)
  assert.ok(!Buffer.from(box).includes('text'))
  assert.notDeepEqual(v.seal('change 1', value), box)
  assert.throws(() => v.open('change 2', box))
  for (const i of [0, 30, box.length - 1]) assert.throws(() => v.open('change 1', box.map((b, k) => k === i ? b ^ 1 : b)))
  assert.throws(() => makeVault({ id: 'x' }, key.map(b => b ^ 1)).open('change 1', box))
})

test('passwords, folders and steps', () => {
  assert.deepEqual(['short', 'aaaaaaaaaaaaaaaaaaaa', 'abcdefghijklmnop'].map(grade), [0, 0, 0])
  assert.ok(grade('correct horse battery staple') >= 2)
  assert.deepEqual([meet('', ''), meet('a', 'a'), meet('', 'a'), meet('b', 'a'), meet('a', '')], ['Go', 'Go', 'Unlock', 'Unlock', 'AskReadable'])
  assert.deepEqual([isSealed(''), isSealed('a')], [false, true])
  const d = { read: 3, copied: null, checked: null, closed: false, ready: false }
  assert.equal(nextStep(d), 'Copy')
  assert.equal(nextStep({ ...d, copied: 3 }), 'Check')
  assert.equal(nextStep({ ...d, copied: 3, checked: 3 }), 'Close')
  assert.equal(nextStep({ ...d, read: 4, copied: 3, checked: 3 }), 'Copy')
  assert.equal(nextStep({ ...d, copied: 3, checked: 3, closed: true }), 'Announce')
  assert.equal(nextStep({ ...d, copied: 3, checked: 3, closed: true, ready: true }), 'Remove')
})

test('a passkey opens the key, and is never the only way in', async () => {
  const code = newCode(), { about, key } = await newVault('caf\u00e9 lantern bicycle', code), secret = new Uint8Array(32).fill(7)
  const lock = await makeLock(about.id, key, 'passkey', secret, { cred: 'abc', name: 'Mac', at: 5 })
  const locks = addPasskey(about.locks, lock), with_ = { ...about, locks }
  assert.deepEqual(locks, [...about.locks, lock])
  assert.deepEqual(await openWithPasskey(with_, { cred: 'abc', secret }), key)
  assert.equal(await openWithPasskey(with_, { cred: 'abd', secret }), null)
  assert.equal(await openWithPasskey(with_, { cred: 'abc', secret: secret.map(() => 8) }), null)
  assert.equal(await openWithPasskey({ ...with_, id: 'other' }, { cred: 'abc', secret }), null)
  assert.deepEqual(await openLocks(with_, code), key)
  // Adding it again takes its place, and only passkeys can be removed.
  const again = await makeLock(about.id, key, 'passkey', secret, { cred: 'abc' })
  assert.deepEqual(addPasskey(locks, again), [...about.locks, again])
  assert.deepEqual(removePasskey(locks, lock.id), about.locks)
  assert.deepEqual(removePasskey(locks, about.locks[0].id), locks)
  const next = await makeLock(about.id, key, 'password', 'another long password')
  assert.deepEqual(setPassword(locks, next), [about.locks[1], lock, next])
})

test('an encrypted backup', async () => {
  const code = newCode(), v = await newVault('lantern bicycle orchard', code)
  const about = { ...v.about, locks: [...v.about.locks, await makeLock(v.id, v.key, 'passkey', new Uint8Array(32), { cred: 'x' })] }
  const text = sealBackup(makeVault(about, v.key), '<opml>Grüße 🌱</opml>'), file = findSealed(text)
  assert.deepEqual(file.locks.map(l => l.kind), ['password', 'code'])
  assert.ok(!text.includes('opml>'))
  assert.equal(openBackup(file, await openLocks(file, code)), '<opml>Grüße 🌱</opml>')
  assert.throws(() => openBackup({ ...file, id: 'other' }, new Uint8Array(32)), /damaged/)
  for (const other of ['', '<opml/>', '{', '{}', '{"format":"x"}', 'null']) assert.equal(findSealed(other), null)
})

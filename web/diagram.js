// Draws diagrams for the app, in a hidden frame. The library for that is large,
// was written by others and needs styles and scripts in the page, which the page
// of the app does not allow. So it runs in one more frame, inside this one. That
// has a sandbox: it belongs to no site, cannot reach the app or what the browser
// stores, can load and send nothing, and only gets the text of a diagram. This
// page is in between because the files come from the app's own store, also without
// a connection, which a frame with a sandbox cannot use.
const RULES = "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; img-src data:; base-uri 'none'; form-action 'none'"
const file = async name => {
  const r = await fetch(name)
  if (!r.ok) throw new Error(`${name} is not there`)
  return r.text()
}
const parts = await Promise.all([file('mermaid.js'), file('draw.js')])

const box = document.createElement('iframe')
box.setAttribute('sandbox', 'allow-scripts')
Object.assign(box, { width: 1200, height: 800 }) // texts are measured
box.srcdoc = `<!doctype html><meta charset="utf-8"><meta http-equiv="Content-Security-Policy" content="${RULES}"><body><script>
addEventListener('message', e => {
  if (e.source !== parent) return
  for (const text of e.data) document.head.append(Object.assign(document.createElement('script'), { text }))
}, { once: true })
</script>`
addEventListener('message', e => {
  if (e.source === parent && e.origin === location.origin) {
    const { id, code, dark } = e.data
    box.contentWindow.postMessage({ id, code, dark }, '*')
  } else if (e.source === box.contentWindow) {
    const { diagrams, diagram, svg, error } = e.data ?? {}
    if (diagrams === 'ready') parent.postMessage({ diagrams }, location.origin)
    else if (Number.isInteger(diagram)) parent.postMessage({ diagram, ...typeof svg === 'string' ? { svg } : { error: String(error) } }, location.origin)
  }
})
box.onload = () => { box.onload = null; box.contentWindow.postMessage(parts, '*') }
document.body.append(box)

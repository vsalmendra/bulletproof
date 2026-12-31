// Draws diagrams for the app, in a hidden frame. The library for that needs
// styles in the page, which the page of the app does not allow, so it has a page
// of its own that can load and send nothing. The app shows the result as an image.
/* global mermaid */
let n = 0
addEventListener('message', async e => {
  if (e.source !== parent || e.origin !== location.origin) return
  const { id, code, dark } = e.data, answer = r => parent.postMessage({ diagram: id, ...r }, location.origin)
  try {
    mermaid.initialize({ startOnLoad: false, securityLevel: 'strict', theme: dark ? 'dark' : 'default', fontFamily: 'system-ui, sans-serif', htmlLabels: false, flowchart: { htmlLabels: false } })
    // An image needs a size of its own. This is done here, because some browsers
    // also hold the app's rules about styles against a drawing that it only reads.
    const { svg } = await mermaid.render(`d${++n}`, code)
    const d = new DOMParser().parseFromString(svg, 'image/svg+xml').documentElement, [, , w, h] = d.getAttribute('viewBox').split(/[\s,]+/).map(Number)
    d.setAttribute('width', Math.ceil(w))
    d.setAttribute('height', Math.ceil(h))
    answer({ svg: new XMLSerializer().serializeToString(d) })
  } catch (x) {
    document.body.replaceChildren()
    answer({ error: String(x?.message ?? x) })
  }
})
parent.postMessage({ diagrams: 'ready' }, location.origin)

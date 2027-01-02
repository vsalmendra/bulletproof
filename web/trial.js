// The outer part of the trial: it only shows how fast typing is in the frame.
const $ = id => document.getElementById(id)
const frame = $('frame')
addEventListener('message', e => {
  if (e.source === frame.contentWindow && Number.isFinite(e.data?.typing)) $('speed').textContent = `Typing: ${Math.round(e.data.typing)} ms`
})
$('fill').onclick = () => { frame.contentWindow.postMessage({ fill: 4000 }, '*'); $('fill').hidden = true }

// The side pane for time tracking, and what timed tasks show in their rows.
// The numbers come from the Dafny code.
import * as core from './core.js'
import { command as cmd, timing } from './core.js'
import { $, el } from './dom.js'

const PREFS = 'bulletproof.pane'
const periods = [['Today', 'Today'], ['Yesterday', 'Yesterday'], ['This week', 'ThisWeek'], ['Last week', 'LastWeek'],
  ['This month', 'ThisMonth'], ['Last month', 'LastMonth'], ['This year', 'ThisYear'], ['All time', 'AllTime']]

export function makePane(page) {
  const box = $('pane')
  let prefs = { open: false, minutes: false, period: 'Today', log: false, report: innerWidth > 900 }
  try { Object.assign(prefs, JSON.parse(localStorage.getItem(PREFS))) } catch { /* start with the defaults */ }
  const set = change => {
    Object.assign(prefs, change)
    try { localStorage.setItem(PREFS, JSON.stringify(prefs)) } catch { /* reported for the outline */ }
  }

  let p = core.panel(page.state, page.wall())
  let title = 'Bulletproof'
  let shape = '' // what the pane was built for
  let live = {} // the parts that change every second
  let beeps = null

  // ----- Sound -----

  let audio = null
  const sound = () => { audio ??= new AudioContext(); if (audio.state === 'suspended') audio.resume(); return audio }
  addEventListener('pointerdown', () => { if (p.tracking || p.session) sound() }, true)
  addEventListener('keydown', () => { if (p.tracking || p.session) sound() }, true)
  function beep(hz, at, length, volume) {
    const a = sound(), o = a.createOscillator(), g = a.createGain(), t = a.currentTime + at
    o.frequency.value = hz
    g.gain.setValueAtTime(0, t)
    g.gain.linearRampToValueAtTime(volume, t + 0.01)
    g.gain.exponentialRampToValueAtTime(0.0001, t + length)
    o.connect(g).connect(a.destination)
    o.start(t)
    o.stop(t + length)
  }

  // ----- Actions -----

  const go = c => page.run(c)
  const track = id => go(timing.track(id, page.wall()))
  const pause = () => go(timing.pause(page.wall()))
  const interrupt = () => go(timing.interrupt())

  // A button that acts on the second click.
  const twice = (label, sure, act, className = '') => {
    let armed = 0
    const b = el('button', { type: 'button', textContent: label, className })
    b.onclick = () => {
      if (armed) { clearTimeout(armed); act() }
      else {
        b.textContent = sure
        b.classList.add('sure')
        armed = setTimeout(() => { armed = 0; b.textContent = label; b.classList.remove('sure') }, 3000)
      }
    }
    return b
  }
  const button = (label, act, className = '', disabled = false) =>
    el('button', { type: 'button', textContent: label, onclick: act, className, disabled })

  // ----- The pane -----

  function build() {
    live = {}
    const parts = []
    const name = x => x.name.trim() || 'Untitled'

    // Tracking
    const t = p.tracking
    const track_ = el('section', { className: 'track' })
    if (t) {
      live.trackTime = el('strong', { className: 'elapsed' })
      track_.append(
        el('div', { className: 'line' }, el('span', { className: 'dot' }), el('span', { className: 'name', textContent: t.name }), live.trackTime),
        live.since = el('button', { type: 'button', className: 'link since', title: 'Change when it began', onclick: () => page.editStart() }),
        el('div', { className: 'buttons' }, button(p.session ? 'Pause and end session' : 'Pause', pause, 'main'),
          p.project && !p.here && button(`Switch to ${name(p.project)}`, () => track(p.project.id))))
    } else if (p.project) {
      track_.append(el('div', { className: 'line' }, el('span', { className: 'name', textContent: name(p.project) })),
        el('div', { className: 'buttons' }, button('Track time', () => track(p.project.id), 'main')))
    } else track_.append(el('p', { className: 'hint', textContent: 'Zoom into an item to track time on it. The item at the top level is the project.' }))
    parts.push(track_)

    // Session
    if (p.session || p.list) {
      const s = el('section', { className: 'session' })
      if (p.session) {
        live.left = el('div', { className: 'big' })
        live.task = el('div', { className: 'big' })
        live.taskName = el('div', { className: 'taskname' })
        live.mark = el('i')
        const nameBox = el('input', { className: 'title', value: p.session.name, ariaLabel: 'Session name' })
        nameBox.onchange = () => go(cmd.setText(p.session.id, nameBox.value, 0, false))
        nameBox.onkeydown = e => { if (e.key === 'Enter') nameBox.blur() }
        s.append(nameBox)
        if (p.sessionList && p.sessionList.id !== p.list?.id) {
          s.append(button(name(p.sessionList), () => page.zoom(p.sessionList.id), 'link'))
        }
        s.append(
          el('div', { className: 'clocks' },
            el('div', {}, el('span', { className: 'label', textContent: 'Session' }), live.left),
            el('div', {}, el('span', { className: 'label', textContent: 'Task' }), live.task)),
          live.taskName,
          el('div', { className: 'gauge' }, live.mark, el('span', { textContent: 'normal' }), el('span', { textContent: 'max' })),
          el('div', { className: 'buttons' },
            button(`Interruption${p.session.breaks ? ` (${p.session.breaks})` : ''}`, interrupt),
            button('−', () => go(timing.uninterrupt()), 'small', !p.session.breaks),
            twice('End session', 'End it?', () => go(timing.finish(page.wall())))))
        s.querySelector('.small').ariaLabel = 'Take back the last interruption'
      } else {
        s.append(el('h2', { textContent: 'Session' }),
          el('div', { className: 'buttons' },
            button('Start session', () => go(timing.begin(p.list.id, page.wall())), 'main', !p.canStart)))
        if (!p.canStart) s.append(el('p', { className: 'hint', textContent: 'Track time on this project to start a session.' }))
      }
      if (p.list) {
        const length = el('input', { type: 'number', min: 1, max: 600, value: p.length, ariaLabel: 'Session length in minutes' })
        length.onchange = () => go(timing.setLength(p.list.id, Math.min(600, Math.max(1, Math.round(length.valueAsNumber) || 60))))
        live.estimate = el('p', { className: 'estimate' })
        s.append(live.estimate, el('div', { className: 'options' },
          el('label', {}, 'Length', length, 'min'),
          el('label', {}, el('input', { type: 'checkbox', checked: prefs.minutes, onchange: e => { set({ minutes: e.target.checked }); tick() } }), 'Hide seconds'),
          p.list && !p.session && button('Stop using as timed tasks', () => go(timing.toggleTimed(p.list.id)), 'link'),
          twice('Reset times', 'Reset all times?', () => go(timing.resetTimes(p.list.id)), 'link')))
      }
      parts.push(s)
    } else if (p.project) {
      parts.push(el('section', {}, button('Use this page as timed tasks', () => go(timing.toggleTimed(page.shown.title.id)), 'link')))
    }

    // Report
    const choose = el('select', { ariaLabel: 'Period', onchange: () => { set({ period: choose.value }); report() } },
      ...periods.map(([label, value]) => el('option', { textContent: label, value, selected: value === prefs.period })))
    live.report = el('div')
    const reports = el('details', { open: prefs.report, ontoggle: () => set({ report: reports.open }) },
      el('summary', { textContent: 'Report' }), choose, live.report)
    parts.push(el('section', { className: 'reports' }, reports))

    // Sessions
    const all = core.sessions(page.state).reverse()
    if (all.length) {
      const list = el('details', { open: prefs.log, ontoggle: () => set({ log: list.open }) }, el('summary', { textContent: `Sessions (${all.length})` }))
      for (const x of all) list.append(sessionCard(x))
      parts.push(el('section', {}, list))
    }

    const places = [['EntriesMark', 'Time entries'], ['SessionsMark', 'Sessions']]
      .map(([what, label]) => [core.marked(page.state, what), label]).filter(([id]) => id !== null)
    if (places.length) {
      parts.push(el('section', { className: 'places' }, 'Open as items: ',
        ...places.flatMap(([id, label], i) => [i ? ', ' : null, button(label, () => page.zoom(id), 'link')])))
    }
    box.replaceChildren(...parts)
    report()
  }

  function sessionCard(x) {
    const at = t => `${core.dayText(t)} ${core.clockText(t)}`
    const input = el('input', { className: 'title', value: x.name, ariaLabel: 'Session name' })
    input.onchange = () => go(cmd.setText(x.id, input.value, 0, false))
    input.onkeydown = e => { if (e.key === 'Enter') input.blur() }
    const rows = [
      ['Started', at(x.start)],
      ['Ended', x.end === null ? 'In progress' : core.dayText(x.end) === core.dayText(x.start) ? core.clockText(x.end) : at(x.end)],
      ['Spent', `${core.units(x.spent)} of ${core.units(x.planned)}`],
      ['Interruptions', x.breaks],
      ['Tasks', x.tasks],
      ['Average per task', x.tasks ? core.units(Math.round(x.spent / x.tasks)) : '–'],
    ]
    return el('div', { className: 'card' }, input,
      el('dl', {}, ...rows.flatMap(([a, b]) => [el('dt', { textContent: a }), el('dd', { textContent: b })])),
      x.end !== null && twice('Delete', 'Delete it?', () => go(timing.remove(x.id)), 'link'))
  }

  function report() {
    const r = core.report(page.state, prefs.period, page.wall())
    const total = r.reduce((n, x) => n + x.seconds, 0)
    if (!total) return live.report.replaceChildren(el('p', { className: 'hint', textContent: 'No time tracked.' }))
    const line = (name, seconds, share) => {
      const bar = el('i')
      bar.style.width = `${share * 100}%`
      return el('div', { className: 'share' }, el('span', { className: 'name', textContent: name }),
        el('span', { textContent: core.units(seconds < 60 ? seconds * 1000 : Math.floor(seconds / 60) * 60000) }), share < 0 ? null : el('span', { className: 'bar' }, bar))
    }
    const sum = line('Total', total, -1)
    sum.classList.add('total')
    live.report.replaceChildren(...r.map(x => line(x.name || 'No project', x.seconds, x.seconds / total)), sum)
  }

  let reportWait = 0
  const laterReport = () => { clearTimeout(reportWait); reportWait = setTimeout(report, 200) }

  const put = (node, text) => { if (node && node.textContent !== text) node.textContent = text }

  /** Shows the current time everywhere. */
  function tick() {
    p = core.panel(page.state, page.wall())
    put(live.trackTime, core.face(p.tracking?.seconds * 1000 || 0))
    if (p.tracking) {
      const { start } = p.tracking, day = core.dayText(start)
      put(live.since, `Since ${day === core.dayText(page.wall()) ? '' : `${day} `}${core.clockText(start)}`)
    }
    put($('clocktime'), p.session ? core.face(p.session.planned - p.session.spent, prefs.minutes) : p.tracking ? core.face(p.tracking.seconds * 1000) : '')
    if (p.session && live.left) {
      const left = p.session.planned - p.session.spent
      put(live.left, core.face(left, prefs.minutes))
      live.left.style.setProperty('--hue', core.sessionHue(left, p.session.planned))
      put(live.task, p.task ? core.face(p.taskMs, prefs.minutes) : '–')
      put(live.taskName, p.task ? p.task.name : 'All tasks are done')
      live.task.style.setProperty('--hue', core.taskHue(p.taskMs, p.allotted))
      live.mark.style.left = `${Math.min(100, p.taskMs / 900 / p.allotted)}%`
    }
    if (live.estimate) {
      const minutes = p.minutes
      const left = p.session ? Math.max(0, p.session.planned - p.session.spent) : p.length * 60000
      const covers = minutes ? Math.floor(left / (minutes * 600)) : 100
      live.estimate.replaceChildren(minutes
        ? `Estimate left: ${core.units(minutes * 60000)} (${p.leaves} ${p.leaves === 1 ? 'task' : 'tasks'}${minutes === p.leaves * 10 ? ' × 10min' : ''}) · timer covers `
        : p.allDone ? 'All tasks are done.' : 'No tasks yet.')
      if (minutes) {
        const share = el('b', { textContent: `${covers}%` })
        share.style.setProperty('--hue', Math.min(100, covers) * 1.35)
        live.estimate.append(share)
      }
    }
    if (p.session) {
      const n = core.beeps(p.session.planned, p.session.spent)
      if (page.owner && beeps !== null && beeps.id === p.session.id && n > beeps.n) for (const i of [0, 1, 2]) beep(880, i * 0.28, 0.2, 0.25)
      beeps = { id: p.session.id, n }
    } else beeps = null
    if (p.session) document.title = `${core.face(p.session.planned - p.session.spent, prefs.minutes)} ${title}`
    else document.title = title
    for (const r of core.liveRows(page.state)) decorate(r)
    if (p.tracking && !box.hidden && new Date().getSeconds() === 0) report()
  }

  // ----- Rows -----

  function decorate(r) {
    const row = page.rows.get(r.id)
    if (!row) return
    let t = row.querySelector('.task')
    if (!t) {
      t = el('div', { className: 'task' },
        el('span', { className: 'chip' }), el('span', { className: 'breaks' }), el('button', { type: 'button', className: 'guess', tabIndex: -1, title: 'Edit the time' }),
        el('button', { type: 'button', className: 'time', tabIndex: -1, title: 'Edit the time' }), el('button', { type: 'button', className: 'single', tabIndex: -1 }))
      row.append(t)
      row.prepend(el('button', { type: 'button', className: 'pin', tabIndex: -1, textContent: '▶' }))
    }
    // The body of the row stays where the drawing code expects it.
    const [chip, breaks, guess, time, single] = t.children
    const pin = row.querySelector('.pin')
    row.toggleAttribute('data-active', r.active)
    row.toggleAttribute('data-step', r.step)
    row.style.setProperty('--hue', core.taskHue(r.ms, r.leaf ? r.allotted : 10))
    pin.hidden = !r.open
    const held = r.pinned ? 'Let go of this task' : 'Work on this task'
    if (pin.title !== held) { pin.title = held; pin.ariaLabel = held }
    put(chip, r.session ? `⏱ ${r.session}` : '')
    put(breaks, r.breaks ? `⚡${r.breaks}` : '')
    put(guess, r.open && r.estimate ? `~${core.units(r.estimate * 60000)}` : '')
    put(time, r.ms >= 1000 || r.active ? core.face(r.ms) : '')
    put(single, r.single ? '◆' : '◇')
    const what = r.single ? 'A single task; what is under it are steps' : 'Mark as a single task'
    if (single.title !== what) { single.title = what; single.ariaLabel = what }
    single.hidden = r.step
  }

  function decorateAll() {
    const list = core.taskRows(page.state)
    const known = new Set(list.map(r => r.id))
    for (const [id, row] of page.rows) {
      if (known.has(id) || !row.querySelector('.task')) continue
      row.querySelector('.task').remove()
      row.querySelector('.pin').remove()
      row.removeAttribute('data-active')
      row.removeAttribute('data-step')
    }
    document.body.classList.toggle('timed', list.length > 0 || !!p.list)
    for (const r of list) decorate(r)
  }

  let doneCount = null
  let waiting = 0

  return {
    draw() {
      p = core.panel(page.state, page.wall())
      decorateAll()
      const done = page.shown.rows.filter(r => r.done).length
      if (page.shown.timed && doneCount?.zoom === page.shown.title?.id && done > doneCount.n && doneCount.rows === page.shown.rows.length) beep(1320, 0, 0.1, 0.05)
      doneCount = { zoom: page.shown.title?.id, n: done, rows: page.shown.rows.length }
      if (prefs.open) page.opened()
      box.hidden = !prefs.open
      document.body.classList.toggle('withpane', prefs.open || page.calendarOpen)
      $('clock').setAttribute('aria-expanded', prefs.open)
      $('clock').classList.toggle('on', !!p.tracking)
      if (prefs.open) {
        // Rebuilding would interrupt typing in the pane, so only do it when
        // something other than the time has changed.
        const s = core.sessions(page.state)
        const next = JSON.stringify([p.project, p.list, p.here, p.tracking?.name, p.tracking?.start, p.session && [p.session.id, p.session.name, p.session.breaks],
          p.sessionList, p.canStart, p.length, s.map(x => [x.id, x.name, x.end, x.breaks, x.tasks, x.planned, x.end && x.spent])])
        if (next !== shape || !live.report) { shape = next; build() }
        else laterReport()
      }
      tick()
    },
    tick,
    title(text) { title = text; document.title = p.session ? `${core.face(p.session.planned - p.session.spent, prefs.minutes)} ${title}` : title },
    /** What was tracked when this was last drawn. */
    now: () => p,
    /** Draws soon. Used while typing, which should not wait for this. */
    later() { clearTimeout(waiting); waiting = setTimeout(() => this.draw(), 250) },
    /** Opens the pane when the page is a timed list. */
    arrived() { if (p.list && !prefs.open) { set({ open: true }); this.draw() } },
    close() { if (prefs.open) { set({ open: false }); this.draw() } },
    toggle() { set({ open: !prefs.open }); this.draw() },
    space() {
      if (p.tracking) pause()
      else if (p.project) track(p.project.id)
      else return false
      return true
    },
    interrupt() { if (!p.session) return false; interrupt(); return true },
    clicked(target) {
      if (target.closest('#clock')) { this.toggle(); return true }
      const edit = target.closest('.task .guess, .task .time')
      if (edit) { page.editTime(Number(edit.closest('[data-id]').dataset.id)); return true }
      const b = target.closest('.pin, .single')
      if (!b) return false
      const id = Number(b.closest('[data-id]').dataset.id)
      go(b.matches('.pin') ? timing.togglePin(id) : timing.toggleSingle(id))
      return true
    },
  }
}

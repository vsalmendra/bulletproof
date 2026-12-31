// The side pane for time tracking, and what timed tasks show in their rows.
// The numbers come from the Dafny code.
import { atSide } from './side.js'
import * as core from './core.js'
import { command as cmd, timing } from './core.js'
import { $, el, narrow, svg } from './dom.js'

// Those that are solid are filled.
const icons = {
  start: 'M7 4.8v10.4l8-5.2z', stop: 'M6 6h8v8H6z', end: 'M5 17V3.5h9.5L12.5 7l2 3.5H5', interruption: 'M11 2.5 4.5 11.5H9L8.5 17.5l7-9.5H11z',
  less: 'M5.5 10h9', reset: 'M4.5 4v4h4M4.9 8a6 6 0 1 1-.6 4', off: 'M3.5 5.5h13M3.5 10h7M3.5 14.5h7M13 11.5l4 4M17 11.5l-4 4',
}
function icon(name) {
  const s = svg(icons[name])
  if (name === 'start' || name === 'stop') s.classList.add('solid')
  return s
}

const PREFS = 'bulletproof.pane'
const periods = [['Today', 'Today'], ['Yesterday', 'Yesterday'], ['This week', 'ThisWeek'], ['Last week', 'LastWeek'],
  ['This month', 'ThisMonth'], ['Last month', 'LastMonth'], ['This year', 'ThisYear'], ['All time', 'AllTime']]

export function makePane(page) {
  const box = $('pane')
  let prefs = { open: false, minutes: false, period: 'Today', log: false, report: innerWidth > 900 }
  try { Object.assign(prefs, JSON.parse(localStorage.getItem(PREFS))) } catch { /* start with the defaults */ }
  if (narrow() || atSide) prefs.open = false // it would cover the outline
  const set = change => {
    Object.assign(prefs, change)
    try { localStorage.setItem(PREFS, JSON.stringify(prefs)) } catch { /* reported for the outline */ }
  }

  let p = core.panel(page.state, page.wall())
  let title = 'Bulletproof'
  let shape = '' // what the pane was built for
  let live = {} // the parts that change every second
  let beeps = null
  let overs = null
  let asked = false // whether the pane asks for more time

  // ----- Sound -----

  let audio = null
  const sound = () => { audio ??= new AudioContext(); if (audio.state === 'suspended') audio.resume(); return audio }
  addEventListener('pointerdown', () => { if (p.tracking || p.session || p.timing) sound() }, true)
  addEventListener('keydown', () => { if (p.tracking || p.session || p.timing) sound() }, true)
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
  const work = (task = null) => go(timing.work(p.list.id, task))
  const rest = () => go(timing.rest())
  const more = n => go(timing.more(n))

  // A button that acts on the second click.
  const twice = (face, sure, act, className = '') => {
    let armed = 0
    const b = button(face, null, className)
    b.onclick = () => {
      if (armed) { clearTimeout(armed); act() }
      else {
        b.replaceChildren(sure)
        b.ariaLabel = null
        b.classList.add('sure')
        armed = setTimeout(() => { armed = 0; fill(b, face); b.classList.remove('sure') }, 3000)
      }
    }
    return b
  }
  // A button has a text, an icon and a text, or only an icon and then a name,
  // and maybe a short text such as a number.
  const fill = (b, face) => {
    const { label, sign, name, text } = typeof face === 'string' ? { label: face } : face
    b.replaceChildren(...[sign && icon(sign), label ?? text].filter(Boolean))
    if (name) { b.title = name; b.ariaLabel = name }
  }
  const button = (face, act, className = '', disabled = false) => {
    const b = el('button', { type: 'button', onclick: act, className, disabled })
    fill(b, face)
    return b
  }

  // ----- The pane -----

  function build() {
    live = {}
    const parts = []
    const name = x => x.name.trim() || 'Untitled'

    // Time tracking
    const t = p.tracking
    const track_ = el('section', { className: 'track' }, el('h2', { textContent: 'Time tracking' }))
    if (t) {
      live.trackTime = el('strong', { className: 'elapsed' })
      const stop = button({ sign: 'stop', label: p.session || p.timing ? 'Stop all' : 'Stop' }, pause, 'main')
      if (p.session || p.timing) stop.title = 'Also stops the timers below'
      track_.append(
        el('div', { className: 'line' }, el('span', { className: 'dot' }), el('span', { className: 'name', textContent: t.name }), live.trackTime),
        live.since = el('button', { type: 'button', className: 'link since', title: 'Change when it began', onclick: () => page.editStart() }),
        el('div', { className: 'buttons' }, stop,
          p.project && !p.here && button(`Switch to ${name(p.project)}`, () => track(p.project.id))))
    } else if (p.project) {
      track_.append(el('div', { className: 'line' }, el('span', { className: 'name', textContent: name(p.project) })),
        el('div', { className: 'buttons' }, button({ sign: 'start', label: 'Track time' }, () => track(p.project.id), 'main')))
    } else track_.append(el('p', { className: 'hint', textContent: 'Zoom into an item to track time on it. The item at the top level is the project.' }))
    parts.push(track_)

    // Session
    const s = el('section', { className: 'session' }, el('h2', { textContent: 'Session' }))
    if (p.session) {
      live.left = el('div', { className: 'big' })
      const nameBox = el('input', { className: 'title', value: p.session.name, ariaLabel: 'Session name' })
      nameBox.onchange = () => go(cmd.setText(p.session.id, nameBox.value, 0, false))
      nameBox.onkeydown = e => { if (e.key === 'Enter') nameBox.blur() }
      const end = twice({ sign: 'end', label: 'End session' }, 'End it?', () => go(timing.finish(page.wall())))
      if (p.timing) end.title = 'Also stops the task'
      s.append(live.left, nameBox,
        el('div', { className: 'buttons' }, end,
          button({ sign: 'interruption', text: p.session.breaks || '', name: `Interruption${p.session.breaks ? ` (${p.session.breaks})` : ''}` }, interrupt, 'small'),
          button({ sign: 'less', name: 'Take back the last interruption' }, () => go(timing.uninterrupt()), 'small', !p.session.breaks)))
    } else s.append(el('div', { className: 'buttons' }, button({ sign: 'start', label: 'Start session' }, () => go(timing.begin(page.wall())), 'main')))
    const length = el('input', { type: 'number', min: 1, max: 600, value: p.length, ariaLabel: 'Session length in minutes' })
    length.onchange = () => go(timing.setLength(Math.min(600, Math.max(1, Math.round(length.valueAsNumber) || 60))))
    s.append(el('div', { className: 'options' },
      el('label', {}, 'Length', length, 'min'),
      el('label', {}, el('input', { type: 'checkbox', checked: prefs.minutes, onchange: e => { set({ minutes: e.target.checked }); tick() } }), 'Hide seconds')))
    parts.push(s)

    // Task
    const k = el('section', { className: 'tasks' }, el('h2', { textContent: 'Task' }))
    if (p.timing) {
      live.task = el('div', { className: 'big' })
      live.mark = el('i')
      k.append(live.task, live.taskName = el('div', { className: 'taskname' }))
      if (p.timing.id !== p.list?.id) k.append(button(name(p.timing), () => page.zoom(p.timing.id), 'link'))
      k.append(el('div', { className: 'gauge' }, live.mark, el('span', { textContent: 'normal' }), el('span', { textContent: 'max' })),
        el('div', { className: 'buttons' }, button({ sign: 'stop', label: 'Stop task' }, rest, 'main'),
          p.list && p.timing.id !== p.list.id && button({ sign: 'start', label: 'Start here' }, () => work(), '', !p.canStart)))
      if (p.over !== null) {
        k.append(el('div', { className: 'over' }, live.over = el('p'),
          el('div', { className: 'buttons' }, ...[5, 10].map(n => button(`${n} more minutes`, () => more(n))))))
      }
    } else if (p.list) {
      k.append(live.taskName = el('div', { className: 'taskname' }),
        el('div', { className: 'buttons' }, button({ sign: 'start', label: 'Start task' }, () => work(), 'main', !p.canStart)))
    }
    if (p.list) {
      live.estimate = el('p', { className: 'estimate' })
      k.append(live.estimate)
      k.querySelector('.buttons').append(twice({ sign: 'reset', name: 'Reset times' }, 'Reset all times?', () => go(timing.resetTimes(p.list.id)), 'small'))
      if (p.timing?.id !== p.list.id) k.querySelector('.buttons').append(button({ sign: 'off', name: 'Stop using as timed tasks' }, () => go(timing.toggleTimed(p.list.id)), 'small'))
    } else if (p.project) {
      k.append(el('div', { className: 'options' }, button('Use this page as timed tasks', () => go(timing.toggleTimed(page.shown.title.id)), 'link')))
    } else if (!p.timing) k.append(el('p', { className: 'hint', textContent: 'Zoom into an item to use what is under it as timed tasks.' }))
    parts.push(k)

    // Report
    const choose = el('select', { ariaLabel: 'Period', onchange: () => { set({ period: choose.value }); report() } },
      ...periods.map(([label, value]) => el('option', { textContent: label, value, selected: value === prefs.period })))
    live.report = el('div')
    live.focus = el('div', { className: 'focus' }, el('p', { textContent: 'Tracked time with a task running' }), el('div'))
    const reports = el('details', { open: prefs.report, ontoggle: () => set({ report: reports.open }) },
      el('summary', { textContent: 'Report' }), choose, live.report, live.focus)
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
    const parts = ['Today', 'Yesterday', 'ThisWeek', 'ThisMonth'], names = Object.fromEntries(periods.map(([label, value]) => [value, label]))
    const focus = core.focus(page.state, parts, page.wall())
    live.focus.hidden = !focus.some(f => f.all)
    live.focus.lastChild.replaceChildren(...focus.map(({ tasks, all }, i) => el('div', {
      title: all ? `${core.units(Math.floor(tasks / 60) * 60000)} of ${core.units(Math.floor(all / 60) * 60000)}` : 'No time tracked',
    }, el('strong', { textContent: all ? `${Math.round(tasks / all * 100)}%` : '–' }), el('span', { textContent: names[parts[i]] }))))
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
    const over = !!p.timing && p.over !== null
    if (over !== asked) { asked = over; if (prefs.open && live.report) build() }
    put(live.trackTime, core.face(p.tracking?.seconds * 1000 || 0))
    if (p.tracking) {
      const { start } = p.tracking, day = core.dayText(start)
      put(live.since, `Since ${day === core.dayText(page.wall()) ? '' : `${day} `}${core.clockText(start)}`)
    }
    put($('clocktime'), p.session ? core.face(p.session.planned - p.session.spent, prefs.minutes)
      : p.tracking ? core.face(p.tracking.seconds * 1000) : p.timing && p.task ? core.face(p.taskMs, prefs.minutes) : '')
    if (p.session && live.left) {
      const left = p.session.planned - p.session.spent
      put(live.left, core.face(left, prefs.minutes))
      live.left.style.setProperty('--hue', core.sessionHue(left, p.session.planned))
    }
    put(live.taskName, p.task ? p.task.name : p.timing ? 'No task is left to do.' : '')
    if (live.task) {
      put(live.task, p.task ? core.face(p.taskMs, prefs.minutes) : '–')
      live.task.style.setProperty('--hue', core.taskHue(p.taskMs, p.allotted))
      live.mark.style.left = `${Math.min(100, p.taskMs / 900 / p.allotted)}%`
    }
    if (live.estimate) {
      const { minutes, leaves } = p
      put(live.estimate, minutes
        ? `Estimate left: ${core.units(minutes * 60000)} (${leaves} ${leaves === 1 ? 'task' : 'tasks'}${minutes === leaves * 10 ? ' × 10min' : ''})`
        : p.allDone ? 'All tasks are done.' : 'No tasks yet.')
    }
    if (p.session) {
      const n = core.beeps(p.session.planned, p.session.spent)
      if (page.owner && beeps !== null && beeps.id === p.session.id && n > beeps.n) for (const i of [0, 1, 2]) beep(880, i * 0.28, 0.2, 0.25)
      beeps = { id: p.session.id, n }
    } else beeps = null
    if (over) {
      // Beeps when the time of a task is over, and every 5 minutes until there is an answer.
      const n = core.beeps(0, p.over), id = p.task?.id
      if (page.owner && overs !== null && n > (overs.id === id ? overs.n : 0)) for (const i of [0, 1]) beep(660, i * 0.35, 0.28, 0.25)
      overs = { id, n }
    } else overs = { id: p.task?.id, n: 0 }
    put(live.over, `The time for this task is over. Without an answer, it stops in ${core.face(Math.max(0, 600000 - (p.over ?? 0)))}.`)
    page.askMore(over ? p.task : null, more, rest)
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
    // The row that has time now, or that would have it next.
    const on = r.active && !!p.timing && p.timing.id === p.list?.id
    row.toggleAttribute('data-active', r.active)
    row.toggleAttribute('data-on', on)
    row.toggleAttribute('data-step', r.step)
    row.style.setProperty('--hue', core.taskHue(r.ms, r.leaf ? r.allotted : 10))
    pin.hidden = !r.open
    put(pin, on ? '■' : '▶')
    const held = on ? 'Stop the time on this task' : 'Start the time on this task'
    if (pin.title !== held) { pin.title = held; pin.ariaLabel = held }
    put(chip, r.overrun ? 'overrun' : r.session ? `⏱ ${r.session}` : '')
    chip.classList.toggle('overrun', r.overrun)
    chip.title = r.overrun ? 'The time of this task was stopped, because it was over and nobody answered' : ''
    put(breaks, r.breaks ? `⚡${r.breaks}` : '')
    put(guess, r.open && r.estimate ? `~${core.units(r.estimate * 60000)}` : '')
    put(time, r.ms >= 1000 || r.active ? core.face(r.ms) : '')
    put(single, r.single ? '◆' : '◇')
    const what = r.single ? 'A single task; what is under it are steps' : 'Mark as a single task'
    if (single.title !== what) { single.title = what; single.ariaLabel = what }
    single.hidden = r.step
  }

  function decorateAll() {
    const list = core.taskRows(page.state).filter(r => !r.untimed)
    const known = new Set(list.map(r => r.id))
    for (const [id, row] of page.rows) {
      if (known.has(id) || !row.querySelector('.task')) continue
      row.querySelector('.task').remove()
      row.querySelector('.pin').remove()
      row.removeAttribute('data-active')
      row.removeAttribute('data-on')
      row.removeAttribute('data-step')
    }
    document.body.classList.toggle('timed', !!p.list)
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
      $('shade').hidden = !(prefs.open || page.calendarOpen)
      $('clock').setAttribute('aria-expanded', prefs.open)
      $('clock').classList.toggle('on', !!(p.tracking || p.session || p.timing))
      if (prefs.open) {
        // Rebuilding would interrupt typing in the pane, so only do it when
        // something other than the time has changed.
        const s = core.sessions(page.state)
        const next = JSON.stringify([p.project, p.list, p.here, p.tracking?.name, p.tracking?.start, p.session && [p.session.id, p.session.name, p.session.breaks],
          p.timing, p.canStart, p.length, s.map(x => [x.id, x.name, x.end, x.breaks, x.tasks, x.planned, x.end && x.spent])])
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
    arrived() { if (p.list && !prefs.open && !narrow() && !atSide) { set({ open: true }); this.draw() } },
    close() { if (prefs.open) { set({ open: false }); this.draw() } },
    toggle() { if (!atSide) set({ open: !prefs.open }); this.draw() },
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
      if (b.matches('.single')) go(timing.toggleSingle(id))
      else if (b.closest('[data-on]')) rest()
      else if (p.list) work(b.closest('[data-id]').dataset.id)
      return true
    },
  }
}

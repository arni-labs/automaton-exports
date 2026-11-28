module composite_record {
  import temper.* from "./temper"

  type CompositeId = Id
  type Phase = Quiet | Tipped | Firing | Escalated | Resolved | Muted
  type Row = {
    status: Phase, title: str, area: str, slug: str, me: CompositeId, need: int, kids: Set[str],
    value: int, detail: str, history: List[int], runs: int, fires: int, streak: int, checked_at: Time,
    real_marks: int, noise_marks: int, agrees: int, overrules: int,
  }
  type Msg = DoOpen_composite({ composite: CompositeId, title: str, area: str, value: int, threshold: int, evidence: str, sql: str, calib: str })
  type Ask = NoAsks
  type AddIn = { title: str, area: str, slug: str, need: int, me: CompositeId }
  type KidIn = { kid: str }
  type JudgedIn = { verdict: str, agreed: bool }
  type TuneIn = { need: int }

  pure val record: RecordDecl = { name: "Composite", status: "status" }
  pure val moves: List[MoveDecl[Phase]] = [
    { name: "add", from: FirstMove },
    { name: "kid_fired", from: Statuses([Quiet, Tipped, Firing, Escalated, Resolved, Muted]) },
    { name: "kid_cleared", from: Statuses([Quiet, Tipped, Firing, Escalated, Resolved, Muted]) },
    { name: "settle", from: Statuses([Tipped]) },
    { name: "verdict", from: Statuses([Quiet, Firing, Escalated, Resolved, Muted]) },
    { name: "mute", from: Statuses([Quiet, Firing, Escalated, Resolved]) },
    { name: "unmute", from: Statuses([Muted]) },
    { name: "tune", from: Statuses([Quiet, Firing, Escalated, Resolved, Muted]) },
  ]
  pure val timers: List[TimerDecl] = [
    { name: "nap", fires: "unmute", when: WaitFor(hours(1)) },
  ]
  pure val marks: List[Mark] = [
    Indexed("slug"),
    MoveSays({ move: "add", says: "Add a monitor made of others: it fires when enough of them fire at once." }),
    MoveSays({ move: "kid_fired", says: "One of its parts is firing." }),
    MoveSays({ move: "kid_cleared", says: "One of its parts went quiet." }),
    MoveSays({ move: "settle", says: "Enough parts fired together, so it raised an alert." }),
    MoveSays({ move: "verdict", says: "The owner judged one of its alerts." }),
    MoveSays({ move: "mute", says: "Mute it: no alerts." }),
    MoveSays({ move: "unmute", says: "Listen again." }),
    MoveSays({ move: "tune", says: "Change how many parts must fire together." }),
    StatusSays({ status: "Quiet", says: "Quiet" }),
    StatusSays({ status: "Tipped", says: "Tipping" }),
    StatusSays({ status: "Firing", says: "Firing" }),
    StatusSays({ status: "Escalated", says: "Escalated" }),
    StatusSays({ status: "Resolved", says: "Resolved" }),
    StatusSays({ status: "Muted", says: "Muted" }),
    FieldSays({ field: "need", says: "Parts that must fire together" }),
    FieldSays({ field: "kids", says: "Parts firing now" }),
    FieldSays({ field: "value", says: "Parts firing" }),
    FieldSays({ field: "agrees", says: "System 1 agreed with the owner" }),
    FieldSays({ field: "overrules", says: "The owner overruled System 1" }),
  ]
  pure val told_nobody: Paths = { applied: None, failed: None, unknown: None, refused: None }

  pure def keep(xs: List[int], v: int): List[int] = if (xs.length() >= 24) xs.tail().append(v) else xs.append(v)

  pure def add_guard(i: AddIn, c: Ctx): bool = and {
    require(i.title != "" and i.slug != "", "A monitor has a title and a short name."),
    require(i.need >= 1, "A composite needs at least one part to fire."),
  }
  pure def add_apply(i: AddIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      status: Quiet, title: i.title, area: i.area, slug: i.slug, me: i.me, need: i.need, kids: Set(),
      value: 0, detail: "", history: [], runs: 0, fires: 0, streak: 0, checked_at: c.now,
      real_marks: 0, noise_marks: 0, agrees: 0, overrules: 0,
    },
    follow: [],
  }
  pure def kid_fired_guard(t: Row, i: KidIn, c: Ctx): bool = require(by_message(c), "Only a part's own message says it fired.")
  pure def kid_fired_apply(t: Row, i: KidIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    val now_kids = t.kids.union(Set(i.kid))
    val next_status = if (t.status == Quiet and now_kids.size() >= t.need) Tipped else t.status
    {
      next: {
        ...t, status: next_status, kids: now_kids, value: now_kids.size(), history: keep(t.history, now_kids.size()),
        detail: format("{} is firing.", [i.kid]),
        streak: if (now_kids.size() >= t.need) t.streak + 1 else 0, runs: t.runs + 1, checked_at: c.now,
      },
      follow: if (next_status == Tipped) [Intent(DoSettle(Nothing))] else [],
    }
  }
  pure def kid_cleared_guard(t: Row, i: KidIn, c: Ctx): bool = require(by_message(c), "Only a part's own message says it went quiet.")
  pure def kid_cleared_apply(t: Row, i: KidIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    val now_kids = t.kids.exclude(Set(i.kid))
    val calm = now_kids.size() < t.need
    {
      next: {
        ...t,
        status: if (calm and (t.status == Firing or t.status == Escalated or t.status == Resolved)) Quiet else t.status,
        kids: now_kids, value: now_kids.size(), history: keep(t.history, now_kids.size()),
        streak: if (calm) 0 else t.streak, runs: t.runs + 1, checked_at: c.now,
      },
      follow: [],
    }
  }
  pure def settle_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_intent(c), "A composite settles only after it tips.")
  pure def settle_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Firing, fires: t.fires + 1 },
    follow: [
      Make({
        record: "Alert",
        id: minted_id(c),
        msg: DoOpen_composite({
          composite: t.me, title: t.title, area: t.area, value: t.value, threshold: t.need, evidence: t.detail, sql: "",
          calib: format("The owner marked {} real and {} noise. System 1 agreed {} times and was overruled {} times.", [as_text(t.real_marks), as_text(t.noise_marks), as_text(t.agrees), as_text(t.overrules)]),
        }),
        paths: told_nobody,
      }),
    ],
  }
  pure def verdict_guard(t: Row, i: JudgedIn, c: Ctx): bool = require(by_message(c), "Only an alert's own message carries the owner's judgment.")
  pure def verdict_apply(t: Row, i: JudgedIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    val counted = i.verdict == "real" or i.verdict == "noise"
    val next_status =
      if (i.verdict == "snooze" and t.status != Muted) Muted
      else if (i.verdict == "resolve" and (t.status == Firing or t.status == Escalated)) Resolved
      else t.status
    {
      next: {
        ...t,
        status: next_status,
        real_marks: if (i.verdict == "real") t.real_marks + 1 else t.real_marks,
        noise_marks: if (i.verdict == "noise") t.noise_marks + 1 else t.noise_marks,
        agrees: if (counted and i.agreed) t.agrees + 1 else t.agrees,
        overrules: if (counted and not(i.agreed)) t.overrules + 1 else t.overrules,
      },
      follow: if (next_status == Muted) [ArmTimer({ timer: "nap", input: DoUnmute(Nothing) })] else [],
    }
  }
  pure def mute_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def mute_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = { next: { ...t, status: Muted, streak: 0 }, follow: [] }
  pure def unmute_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def unmute_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Quiet, streak: 0, kids: Set(), value: 0 },
    follow: [CancelTimer("nap")],
  }
  pure def tune_guard(t: Row, i: TuneIn, c: Ctx): bool = require(i.need >= 1, "A composite needs at least one part to fire.")
  pure def tune_apply(t: Row, i: TuneIn, c: Ctx): Move[Row, Do, Msg, Ask] = { next: { ...t, need: i.need }, follow: [] }

  val composite_judgments_add_up: bool = rule(every(composite_record_rows, m => m.agrees + m.overrules <= m.real_marks + m.noise_marks), "System 1's agreements and overrules never outnumber the owner's judgments.")
  // temper:generated begin
  // temper:generated end
}

module monitor_record {
  import temper.* from "./temper"
  import composite_record as composite_record

  type MonitorId = Id
  type Phase = Quiet | Tipped | Firing | Escalated | Resolved | Muted
  type Row = {
    status: Phase, title: str, area: str, slug: str, sql: str, threshold: int, above: bool,
    me: MonitorId, parent: Opt[composite_record::CompositeId],
    value: int, detail: str, history: List[int], ok: bool, error: str, checking: bool,
    runs: int, fires: int, streak: int, checked_at: Time,
    real_marks: int, noise_marks: int, agrees: int, overrules: int,
    app_id: str, fast: bool,
  }
  type Msg =
    | DoOpen({ monitor: MonitorId, title: str, area: str, value: int, threshold: int, evidence: str, sql: str, calib: str })
    | DoKid_fired({ kid: str })
    | DoKid_cleared({ kid: str })
  type Ask = { sql: str }
  type AddIn = { title: str, area: str, slug: str, sql: str, threshold: int, above: bool, me: MonitorId, parent: Opt[composite_record::CompositeId] }
  type HeardIn = { ok: bool, status: int, v: int, d: str }
  type JudgedIn = { verdict: str, agreed: bool }
  type TuneIn = { sql: str, threshold: int, above: bool }
  type ClaimIn = { me: MonitorId }
  type RegisterIn = { title: str, area: str, slug: str, sql: str, threshold: int, above: bool, me: MonitorId, parent: Opt[composite_record::CompositeId], app_id: str }
  type ScopeIn = { app_id: str }
  type PaceIn = { fast: bool }

  pure val record: RecordDecl = { name: "Monitor", status: "status" }
  pure val moves: List[MoveDecl[Phase]] = [
    { name: "add", from: FirstMove },
    { name: "run", from: Statuses([Quiet, Firing, Escalated, Resolved]) },
    { name: "heard", from: Statuses([Quiet, Tipped, Firing, Escalated, Resolved, Muted]) },
    { name: "heard_lost", from: Statuses([Quiet, Tipped, Firing, Escalated, Resolved, Muted]) },
    { name: "settle", from: Statuses([Tipped]) },
    { name: "report_firing", from: Statuses([Firing, Escalated]) },
    { name: "report_quiet", from: Statuses([Quiet]) },
    { name: "judged", from: Statuses([Quiet, Firing, Escalated, Resolved, Muted]) },
    { name: "mute", from: Statuses([Quiet, Firing, Escalated, Resolved]) },
    { name: "unmute", from: Statuses([Muted]) },
    { name: "tune", from: Statuses([Quiet, Firing, Escalated, Resolved, Muted]) },
    { name: "claim", from: Statuses([Quiet, Firing, Escalated, Resolved, Muted]) },
    { name: "register", from: FirstMove },
    { name: "scope", from: Statuses([Quiet, Firing, Escalated, Resolved, Muted]) },
    { name: "pace", from: Statuses([Quiet, Firing, Escalated, Resolved]) },
  ]
  pure val initial: { app_id: str, fast: bool } = { app_id: "", fast: false }
  pure val timers: List[TimerDecl] = [
    { name: "tick", fires: "run", when: WaitFromRecord },
    { name: "wake", fires: "unmute", when: WaitFor(hours(1)) },
  ]
  pure val marks: List[Mark] = [
    Indexed("slug"),
    MoveSays({ move: "add", says: "Add a monitor: a sliding-window query on DEN that runs every five minutes." }),
    MoveSays({ move: "run", says: "Run the query now." }),
    MoveSays({ move: "heard", says: "DEN answered the query." }),
    MoveSays({ move: "heard_lost", says: "The query got no answer." }),
    MoveSays({ move: "settle", says: "The monitor fired and raised an alert." }),
    MoveSays({ move: "report_firing", says: "Tell its composite it is still firing." }),
    MoveSays({ move: "report_quiet", says: "Tell its composite it is quiet." }),
    MoveSays({ move: "judged", says: "The owner judged one of its alerts." }),
    MoveSays({ move: "mute", says: "Mute it: no queries, no alerts." }),
    MoveSays({ move: "unmute", says: "Listen again." }),
    MoveSays({ move: "tune", says: "Change its query or its threshold." }),
    MoveSays({ move: "claim", says: "Write down the monitor's own id, so its alerts find their way back." }),
    FieldSays({ field: "me", says: "Own id" }),
    StatusSays({ status: "Quiet", says: "Quiet" }),
    StatusSays({ status: "Tipped", says: "Tipping" }),
    StatusSays({ status: "Firing", says: "Firing" }),
    StatusSays({ status: "Escalated", says: "Escalated" }),
    StatusSays({ status: "Resolved", says: "Resolved" }),
    StatusSays({ status: "Muted", says: "Muted" }),
    FieldSays({ field: "threshold", says: "Threshold" }),
    FieldSays({ field: "above", says: "Fires at or above the threshold" }),
    FieldSays({ field: "sql", says: "Query" }),
    FieldSays({ field: "value", says: "Last value" }),
    FieldSays({ field: "detail", says: "What it saw" }),
    FieldSays({ field: "agrees", says: "System 1 agreed with the owner" }),
    FieldSays({ field: "overrules", says: "The owner overruled System 1" }),
    Indexed("app_id"),
    MoveSays({ move: "register", says: "Add a monitor for one app, or for the whole platform when the app is left empty." }),
    MoveSays({ move: "scope", says: "Point the monitor at one app, or at the whole platform when the app is left empty." }),
    FieldSays({ field: "app_id", says: "App" }),
    MoveSays({ move: "pace", says: "Check every minute instead of every five, for what must page at once." }),
    FieldSays({ field: "fast", says: "Checks every minute" }),
  ]
  pure val den_paths: ModulePaths = { applied: ["heard"], failed: ["heard_lost"], unknown: ["heard_lost"], refused: ["heard_lost"] }
  pure val told_nobody: Paths = { applied: None, failed: None, unknown: None, refused: None }

  pure def tick_wait(t: Row): Millis = if (t.fast) minutes(1) else minutes(5)
  pure def crossed(t: Row, v: int): bool = if (t.above) v >= t.threshold else v <= t.threshold
  pure def keep(xs: List[int], v: int): List[int] = if (xs.length() >= 24) xs.tail().append(v) else xs.append(v)

  pure def add_guard(i: AddIn, c: Ctx): bool = and {
    require(i.title != "" and i.slug != "", "A monitor has a title and a short name."),
    require(i.sql != "", "A monitor has a DEN query."),
  }
  pure def add_apply(i: AddIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      status: Quiet, title: i.title, area: i.area, slug: i.slug, sql: i.sql, threshold: i.threshold, above: i.above,
      me: i.me, parent: i.parent,
      value: 0, detail: "", history: [], ok: true, error: "", checking: false,
      runs: 0, fires: 0, streak: 0, checked_at: c.now,
      real_marks: 0, noise_marks: 0, agrees: 0, overrules: 0,
      app_id: "", fast: false,
    },
    follow: [ArmTimer({ timer: "tick", input: DoRun(Nothing) })],
  }
  pure def register_guard(i: RegisterIn, c: Ctx): bool = and {
    require(i.title != "" and i.slug != "", "A monitor has a title and a short name."),
    require(i.sql != "", "A monitor has a DEN query."),
  }
  pure def register_apply(i: RegisterIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      status: Quiet, title: i.title, area: i.area, slug: i.slug, sql: i.sql, threshold: i.threshold, above: i.above,
      me: i.me, parent: i.parent,
      value: 0, detail: "", history: [], ok: true, error: "", checking: false,
      runs: 0, fires: 0, streak: 0, checked_at: c.now,
      real_marks: 0, noise_marks: 0, agrees: 0, overrules: 0,
      app_id: i.app_id, fast: false,
    },
    follow: [ArmTimer({ timer: "tick", input: DoRun(Nothing) })],
  }
  pure def scope_guard(t: Row, i: ScopeIn, c: Ctx): bool = true
  pure def scope_apply(t: Row, i: ScopeIn, c: Ctx): Move[Row, Do, Msg, Ask] = { next: { ...t, app_id: i.app_id }, follow: [] }
  pure def pace_guard(t: Row, i: PaceIn, c: Ctx): bool = true
  pure def pace_apply(t: Row, i: PaceIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, fast: i.fast },
    follow: [CancelTimer("tick"), ArmTimer({ timer: "tick", input: DoRun(Nothing) })],
  }
  pure def run_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def run_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, checking: true },
    follow: [RunModule({ mod: "den_door", input: { sql: t.sql }, paths: den_paths })],
  }
  pure def heard_guard(t: Row, i: HeardIn, c: Ctx): bool = require(by_module_answer(c), "Only DEN's answer ends a query.")
  pure def heard_apply(t: Row, i: HeardIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    val hit = i.ok and crossed(t, i.v)
    val next_status =
      if (t.status == Muted or t.status == Tipped) t.status
      else if (not(i.ok)) t.status
      else if (hit) (if (t.status == Firing and t.streak >= 2) Escalated else if (t.status == Quiet) Tipped else t.status)
      else Quiet
    {
      next: {
        ...t,
        status: next_status,
        value: if (i.ok) i.v else t.value,
        detail: if (i.ok) i.d else t.detail,
        history: if (i.ok) keep(t.history, i.v) else t.history,
        ok: i.ok,
        error: if (i.ok) "" else i.d,
        checking: false,
        runs: t.runs + 1,
        streak: if (hit) t.streak + 1 else 0,
        checked_at: c.now,
      },
      follow: if (next_status == Tipped) [
        ArmTimer({ timer: "tick", input: DoRun(Nothing) }),
        Intent(DoSettle(Nothing)),
      ] else if (next_status == Firing or next_status == Escalated) [
        ArmTimer({ timer: "tick", input: DoRun(Nothing) }),
        Intent(DoReport_firing(Nothing)),
      ] else if (next_status == Quiet) [
        ArmTimer({ timer: "tick", input: DoRun(Nothing) }),
        Intent(DoReport_quiet(Nothing)),
      ] else if (next_status == Resolved) [
        ArmTimer({ timer: "tick", input: DoRun(Nothing) }),
      ] else [],
    }
  }
  pure def heard_lost_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_module_answer(c), "Only DEN's answer ends a query.")
  pure def heard_lost_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    val next_status = t.status
    {
      next: { ...t, ok: false, error: "DEN gave no answer.", checking: false, runs: t.runs + 1, streak: 0, checked_at: c.now },
      follow: if (next_status == Muted) [] else [ArmTimer({ timer: "tick", input: DoRun(Nothing) })],
    }
  }
  pure def settle_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_intent(c), "A monitor settles only after it tips.")
  pure def settle_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Firing, fires: t.fires + 1 },
    follow: [
      Make({
        record: "Alert",
        id: minted_id(c),
        msg: DoOpen({
          monitor: t.me, title: t.title, area: t.area, value: t.value, threshold: t.threshold, evidence: t.detail, sql: t.sql,
          calib: format("The owner marked {} real and {} noise. System 1 agreed {} times and was overruled {} times.", [as_text(t.real_marks), as_text(t.noise_marks), as_text(t.agrees), as_text(t.overrules)]),
        }),
        paths: told_nobody,
      }),
      SendToRecordIfAny({ to: t.parent, msg: DoKid_fired({ kid: t.slug }), paths: told_nobody }),
    ],
  }
  pure def report_firing_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_intent(c), "A monitor reports after it hears DEN.")
  pure def report_firing_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: t,
    follow: [SendToRecordIfAny({ to: t.parent, msg: DoKid_fired({ kid: t.slug }), paths: told_nobody })],
  }
  pure def report_quiet_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_intent(c), "A monitor reports after it hears DEN.")
  pure def report_quiet_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: t,
    follow: [SendToRecordIfAny({ to: t.parent, msg: DoKid_cleared({ kid: t.slug }), paths: told_nobody })],
  }
  pure def judged_guard(t: Row, i: JudgedIn, c: Ctx): bool = require(by_message(c), "Only an alert's own message carries the owner's judgment.")
  pure def judged_apply(t: Row, i: JudgedIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    val counted = i.verdict == "real" or i.verdict == "noise"
    val next_status =
      if (i.verdict == "snooze" and t.status != Muted) Muted
      else if (i.verdict == "resolve" and (t.status == Firing or t.status == Escalated)) Resolved
      else t.status
    {
      next: {
        ...t,
        status: next_status,
        real_marks: if (i.verdict == "real") t.real_marks + 1 else t.real_marks,
        noise_marks: if (i.verdict == "noise") t.noise_marks + 1 else t.noise_marks,
        agrees: if (counted and i.agreed) t.agrees + 1 else t.agrees,
        overrules: if (counted and not(i.agreed)) t.overrules + 1 else t.overrules,
      },
      follow: if (next_status == Muted) [
        CancelTimer("tick"),
        ArmTimer({ timer: "wake", input: DoUnmute(Nothing) }),
      ] else [],
    }
  }
  pure def mute_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def mute_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Muted, streak: 0 },
    follow: [CancelTimer("tick")],
  }
  pure def unmute_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def unmute_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Quiet, streak: 0 },
    follow: [CancelTimer("wake"), ArmTimer({ timer: "tick", input: DoRun(Nothing) })],
  }
  pure def claim_guard(t: Row, i: ClaimIn, c: Ctx): bool = true
  pure def claim_apply(t: Row, i: ClaimIn, c: Ctx): Move[Row, Do, Msg, Ask] = { next: { ...t, me: i.me }, follow: [] }
  pure def tune_guard(t: Row, i: TuneIn, c: Ctx): bool = require(i.sql != "", "A monitor keeps a DEN query.")
  pure def tune_apply(t: Row, i: TuneIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, sql: i.sql, threshold: i.threshold, above: i.above },
    follow: [],
  }

  val judgments_add_up: bool = rule(every(monitor_record_rows, m => m.agrees + m.overrules <= m.real_marks + m.noise_marks), "System 1's agreements and overrules never outnumber the owner's judgments.")
  val firing_has_fired: bool = rule(every(monitor_record_rows, m => (m.status != Firing and m.status != Escalated) or m.fires >= 1), "A firing monitor has raised at least one alert.")
  // temper:generated begin
  // temper:generated end
}

module alert_record {
  import temper.* from "./temper"
  import composite_record as composite_record
  import monitor_record as monitor_record

  type AlertId = Id
  type Phase = Triaging | Judged | Investigating | Found | Real | Noise | Snoozed | Resolved
  type Row = {
    status: Phase, monitor: Opt[monitor_record::MonitorId], composite: Opt[composite_record::CompositeId], title: str, area: str, value: int, threshold: int,
    evidence: str, sql: str, calib: str, opened_at: Time,
    s1_done: bool, s1_real: bool, s1_severity: int, s1_summary: str, s1_model: str, judged_at: Time,
    paged: bool, page_note: str,
  }
  type Msg =
    | DoJudged({ verdict: str, agreed: bool })
    | DoVerdict({ verdict: str, agreed: bool })
    | DoBegin({ title: str, area: str, evidence: str, sql: str, summary: str })
  type TriageAsk = { title: str, area: str, value: int, threshold: int, evidence: str, calib: str }
  type PageAsk = { title: str, area: str, severity: int, summary: str, evidence: str }
  type Ask = AskTriage(TriageAsk) | AskPage(PageAsk)
  type OpenIn = { monitor: monitor_record::MonitorId, title: str, area: str, value: int, threshold: int, evidence: str, sql: str, calib: str }
  type OpenCompositeIn = { composite: composite_record::CompositeId, title: str, area: str, value: int, threshold: int, evidence: str, sql: str, calib: str }
  type TriagedIn = { ok: bool, real: bool, severity: int, summary: str, model: str }
  type PagedIn = { ok: bool, status: int, note: str }

  pure val record: RecordDecl = { name: "Alert", status: "status" }
  pure val moves: List[MoveDecl[Phase]] = [
    { name: "open", from: FirstMove },
    { name: "open_composite", from: FirstMove },
    { name: "triaged", from: Statuses([Triaging]) },
    { name: "triage_lost", from: Statuses([Triaging]) },
    { name: "investigate", from: Statuses([Judged, Found]) },
    { name: "cause_found", from: Statuses([Investigating]) },
    { name: "mark_real", from: Statuses([Judged, Investigating, Found]) },
    { name: "mark_noise", from: Statuses([Judged, Investigating, Found]) },
    { name: "snooze", from: Statuses([Judged, Investigating, Found, Real]) },
    { name: "resolve", from: Statuses([Judged, Investigating, Found, Real]) },
    { name: "paged", from: Statuses([Triaging, Judged, Investigating, Found, Real, Noise, Snoozed, Resolved]) },
    { name: "page_lost", from: Statuses([Triaging, Judged, Investigating, Found, Real, Noise, Snoozed, Resolved]) },
  ]
  pure val initial: { paged: bool, page_note: str } = { paged: false, page_note: "" }
  pure val marks: List[Mark] = [
    Indexed("area"),
    MoveSays({ move: "open", says: "A monitor fired and opened this alert." }),
    MoveSays({ move: "open_composite", says: "Several monitors fired together and opened this alert." }),
    MoveSays({ move: "triaged", says: "System 1 judged the evidence." }),
    MoveSays({ move: "triage_lost", says: "System 1 gave no answer." }),
    MoveSays({ move: "investigate", says: "Wake System 2 to dig into it." }),
    MoveSays({ move: "cause_found", says: "System 2 found a likely root cause." }),
    MoveSays({ move: "mark_real", says: "Real: this is worth my attention." }),
    MoveSays({ move: "mark_noise", says: "Noise: not worth an alert." }),
    MoveSays({ move: "snooze", says: "Snooze its monitor for an hour." }),
    MoveSays({ move: "resolve", says: "Resolved: it is handled." }),
    MoveSays({ move: "paged", says: "On-call heard about it." }),
    MoveSays({ move: "page_lost", says: "On-call could not be told." }),
    FieldSays({ field: "paged", says: "On-call was told" }),
    FieldSays({ field: "page_note", says: "What on-call answered" }),
    StatusSays({ status: "Triaging", says: "Triaging" }),
    StatusSays({ status: "Judged", says: "Needs review" }),
    StatusSays({ status: "Investigating", says: "Investigating" }),
    StatusSays({ status: "Found", says: "Root cause found" }),
    StatusSays({ status: "Real", says: "Confirmed real" }),
    StatusSays({ status: "Noise", says: "Dismissed as noise" }),
    StatusSays({ status: "Snoozed", says: "Snoozed" }),
    StatusSays({ status: "Resolved", says: "Resolved" }),
    FieldSays({ field: "s1_real", says: "System 1 thinks it is real" }),
    FieldSays({ field: "s1_severity", says: "Severity" }),
    FieldSays({ field: "s1_summary", says: "System 1's read" }),
    FieldSays({ field: "s1_done", says: "System 1 has judged" }),
    FieldSays({ field: "evidence", says: "What the monitor saw" }),
  ]
  pure val triage_paths: ModulePaths = { applied: ["triaged"], failed: ["triage_lost"], unknown: ["triage_lost"], refused: ["triage_lost"] }
  pure val page_paths: ModulePaths = { applied: ["paged"], failed: ["page_lost"], unknown: ["page_lost"], refused: ["page_lost"] }
  pure val told_nobody: Paths = { applied: None, failed: None, unknown: None, refused: None }

  pure def open_guard(i: OpenIn, c: Ctx): bool = require(i.title != "", "An alert names its monitor.")
  pure def open_apply(i: OpenIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      status: Triaging, monitor: Some(i.monitor), composite: None, title: i.title, area: i.area, value: i.value, threshold: i.threshold,
      evidence: i.evidence, sql: i.sql, calib: i.calib, opened_at: c.now,
      s1_done: false, s1_real: false, s1_severity: 0, s1_summary: "", s1_model: "", judged_at: c.now,
      paged: false, page_note: "",
    },
    follow: [RunModule({ mod: "triage_door", input: AskTriage({ title: i.title, area: i.area, value: i.value, threshold: i.threshold, evidence: i.evidence, calib: i.calib }), paths: triage_paths })],
  }
  pure def open_composite_guard(i: OpenCompositeIn, c: Ctx): bool = require(i.title != "", "An alert names its monitor.")
  pure def open_composite_apply(i: OpenCompositeIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      status: Triaging, monitor: None, composite: Some(i.composite), title: i.title, area: i.area, value: i.value, threshold: i.threshold,
      evidence: i.evidence, sql: i.sql, calib: i.calib, opened_at: c.now,
      s1_done: false, s1_real: false, s1_severity: 0, s1_summary: "", s1_model: "", judged_at: c.now,
      paged: false, page_note: "",
    },
    follow: [RunModule({ mod: "triage_door", input: AskTriage({ title: i.title, area: i.area, value: i.value, threshold: i.threshold, evidence: i.evidence, calib: i.calib }), paths: triage_paths })],
  }
  pure def triaged_guard(t: Row, i: TriagedIn, c: Ctx): bool = require(by_module_answer(c), "Only System 1's answer judges an alert.")
  pure def triaged_apply(t: Row, i: TriagedIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    val sev = if (i.severity < 0) 0 else if (i.severity > 3) 3 else i.severity
    val next_status = if (i.ok and i.real and sev >= 2) Investigating else Judged
    {
      next: {
        ...t, status: next_status, s1_done: i.ok, s1_real: i.ok and i.real, s1_severity: if (i.ok) sev else 0,
        s1_summary: if (i.ok or i.summary != "") i.summary else "System 1 could not judge this one.", s1_model: i.model, judged_at: c.now,
      },
      follow: if (next_status == Investigating) [
        MakeIfMissing({ record: "Investigation", id: own_id(c), msg: DoBegin({ title: t.title, area: t.area, evidence: t.evidence, sql: t.sql, summary: i.summary }), paths: told_nobody }),
        RunModule({ mod: "page_door", input: AskPage({ title: t.title, area: t.area, severity: sev, summary: i.summary, evidence: t.evidence }), paths: page_paths }),
      ] else [],
    }
  }
  pure def triage_lost_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_module_answer(c), "Only System 1's answer judges an alert.")
  pure def triage_lost_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Judged, s1_summary: "System 1 gave no answer.", judged_at: c.now },
    follow: [],
  }
  pure def investigate_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def investigate_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Investigating },
    follow: [MakeIfMissing({ record: "Investigation", id: own_id(c), msg: DoBegin({ title: t.title, area: t.area, evidence: t.evidence, sql: t.sql, summary: t.s1_summary }), paths: told_nobody })],
  }
  pure def cause_found_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def cause_found_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Found },
    follow: [],
  }
  pure def paged_guard(t: Row, i: PagedIn, c: Ctx): bool = require(by_module_answer(c), "Only the page's answer says on-call heard.")
  pure def paged_apply(t: Row, i: PagedIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, paged: i.ok, page_note: i.note },
    follow: [],
  }
  pure def page_lost_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_module_answer(c), "Only the page's answer says on-call heard.")
  pure def page_lost_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, paged: false, page_note: "The page did not go out." },
    follow: [],
  }
  pure def mark_real_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def mark_real_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Real },
    follow: [
      SendToRecordIfAny({ to: t.monitor, msg: DoJudged({ verdict: "real", agreed: t.s1_done and t.s1_real }), paths: told_nobody }),
      SendToRecordIfAny({ to: t.composite, msg: DoVerdict({ verdict: "real", agreed: t.s1_done and t.s1_real }), paths: told_nobody }),
    ],
  }
  pure def mark_noise_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def mark_noise_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Noise },
    follow: [
      SendToRecordIfAny({ to: t.monitor, msg: DoJudged({ verdict: "noise", agreed: t.s1_done and not(t.s1_real) }), paths: told_nobody }),
      SendToRecordIfAny({ to: t.composite, msg: DoVerdict({ verdict: "noise", agreed: t.s1_done and not(t.s1_real) }), paths: told_nobody }),
    ],
  }
  pure def snooze_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def snooze_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Snoozed },
    follow: [
      SendToRecordIfAny({ to: t.monitor, msg: DoJudged({ verdict: "snooze", agreed: false }), paths: told_nobody }),
      SendToRecordIfAny({ to: t.composite, msg: DoVerdict({ verdict: "snooze", agreed: false }), paths: told_nobody }),
    ],
  }
  pure def resolve_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def resolve_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Resolved },
    follow: [
      SendToRecordIfAny({ to: t.monitor, msg: DoJudged({ verdict: "resolve", agreed: false }), paths: told_nobody }),
      SendToRecordIfAny({ to: t.composite, msg: DoVerdict({ verdict: "resolve", agreed: false }), paths: told_nobody }),
    ],
  }

  val severity_in_range: bool = rule(every(alert_record_rows, a => a.s1_severity >= 0 and a.s1_severity <= 3), "System 1's severity is between zero and three.")
  // temper:generated begin
  // temper:generated end
}

module investigation_record {
  import temper.* from "./temper"

  type InvestigationId = Id
  type Phase = Digging | Found | Stuck
  type Row = {
    status: Phase, title: str, area: str, evidence: str, sql: str, s1_summary: str,
    root_cause: str, next_step: str, app_id: str, trace_id: str, findings: str, queries: int, model: str,
    started_at: Time, done_at: Time, tries: int, run_id: str,
  }
  type Msg = NoMsgs
  type Ask = { title: str, area: str, evidence: str, summary: str }
  type BeginIn = { title: str, area: str, evidence: str, sql: str, summary: str }
  type DispatchedIn = { ok: bool, status: int, run_id: str, error: str }
  type FoundIn = { ok: bool, root_cause: str, next_step: str, app_id: str, trace_id: str, findings: str, queries: int, model: str }

  pure val record: RecordDecl = { name: "Investigation", status: "status" }
  pure val moves: List[MoveDecl[Phase]] = [
    { name: "begin", from: FirstMove },
    { name: "found", from: Statuses([Digging]) },
    { name: "stuck", from: Statuses([Digging]) },
    { name: "lost", from: Statuses([Digging]) },
    { name: "dig_again", from: Statuses([Found, Stuck]) },
    { name: "dispatched", from: Statuses([Digging]) },
    { name: "dispatch_failed", from: Statuses([Digging]) },
    { name: "timed_out", from: Statuses([Digging]) },
  ]
  pure val initial: { run_id: str } = { run_id: "" }
  pure val status_timers: List[StatusTimer[Phase]] = [{ name: "dig_deadline", while_in: Digging, after: minutes(35), fires: "timed_out" }]
  pure val marks: List[Mark] = [
    MoveSays({ move: "begin", says: "System 2 starts digging." }),
    MoveSays({ move: "found", says: "System 2 found a likely cause." }),
    MoveSays({ move: "stuck", says: "System 2 could not find a cause." }),
    MoveSays({ move: "lost", says: "System 2 gave no answer." }),
    MoveSays({ move: "dig_again", says: "Dig again with fresh data." }),
    MoveSays({ move: "dispatched", says: "Codex started digging in its own sandbox." }),
    MoveSays({ move: "dispatch_failed", says: "Codex could not be started." }),
    MoveSays({ move: "timed_out", says: "Codex did not report back in 35 minutes." }),
    FieldSays({ field: "run_id", says: "Codex sandbox" }),
    StatusSays({ status: "Digging", says: "Digging" }),
    StatusSays({ status: "Found", says: "Found a cause" }),
    StatusSays({ status: "Stuck", says: "Stuck" }),
    FieldSays({ field: "root_cause", says: "Likely cause" }),
    FieldSays({ field: "next_step", says: "Next step" }),
  ]
  pure val dig_paths: ModulePaths = { applied: ["dispatched", "dispatch_failed"], failed: ["lost"], unknown: ["lost"], refused: ["lost"] }

  pure def begin_guard(i: BeginIn, c: Ctx): bool = require(i.title != "", "An investigation names its alert.")
  pure def begin_apply(i: BeginIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      status: Digging, title: i.title, area: i.area, evidence: i.evidence, sql: i.sql, s1_summary: i.summary,
      root_cause: "", next_step: "", app_id: "", trace_id: "", findings: "", queries: 0, model: "",
      started_at: c.now, done_at: c.now, tries: 1, run_id: "",
    },
    follow: [RunModule({ mod: "s2_dispatch", input: { title: i.title, area: i.area, evidence: i.evidence, summary: i.summary }, paths: dig_paths })],
  }
  pure def found_guard(t: Row, i: FoundIn, c: Ctx): bool = require(i.ok and i.root_cause != "", "System 2 names a cause.")
  pure def found_apply(t: Row, i: FoundIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      ...t, status: Found, root_cause: i.root_cause, next_step: i.next_step, app_id: i.app_id, trace_id: i.trace_id,
      findings: i.findings, queries: if (i.queries < 0) 0 else i.queries, model: i.model, done_at: c.now,
    },
    follow: [],
  }
  pure def stuck_guard(t: Row, i: FoundIn, c: Ctx): bool = true
  pure def stuck_apply(t: Row, i: FoundIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Stuck, findings: i.findings, app_id: i.app_id, trace_id: i.trace_id, queries: if (i.queries < 0) 0 else i.queries, model: i.model, done_at: c.now },
    follow: [],
  }
  pure def lost_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_module_answer(c), "Only System 2's answer ends a dig.")
  pure def lost_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Stuck, findings: "System 2 gave no answer.", done_at: c.now },
    follow: [],
  }
  pure def dispatched_guard(t: Row, i: DispatchedIn, c: Ctx): bool = and {
    require(by_module_answer(c), "Only the dispatch's answer starts Codex."),
    require(i.ok, "The sandbox started."),
  }
  pure def dispatched_apply(t: Row, i: DispatchedIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, run_id: i.run_id, model: "codex" },
    follow: [],
  }
  pure def dispatch_failed_guard(t: Row, i: DispatchedIn, c: Ctx): bool = require(by_module_answer(c), "Only the dispatch's answer says Codex did not start.")
  pure def dispatch_failed_apply(t: Row, i: DispatchedIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Stuck, run_id: i.run_id, findings: i.error, done_at: c.now },
    follow: [],
  }
  pure def timed_out_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def timed_out_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Stuck, findings: "Codex did not report back in 35 minutes.", done_at: c.now },
    follow: [],
  }
  pure def dig_again_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def dig_again_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Digging, tries: t.tries + 1 },
    follow: [RunModule({ mod: "s2_dispatch", input: { title: t.title, area: t.area, evidence: t.evidence, summary: t.s1_summary }, paths: dig_paths })],
  }

  val found_names_a_cause: bool = rule(every(investigation_record_rows, v => v.status != Found or v.root_cause != ""), "A found investigation always names a likely cause.")
  // temper:generated begin
  // temper:generated end
}

module experiment_record {
  import temper.* from "./temper"

  type ExperimentId = Id
  type Phase = Running | Kept | RolledBack
  type Row = {
    status: Phase, app_id: str, title: str, hypothesis: str, before_ref: str, after_ref: str,
    metric_sql: str, higher_is_better: bool, baseline_value: int, live_value: int, window_summary: str,
    history: List[int], ok: bool, error: str, checking: bool, measures: int,
    opened_at: Time, measured_at: Time, decided_at: Time, verdict_note: str,
  }
  type Msg = NoMsgs
  type Ask = { sql: str }
  type OpenIn = { app_id: str, title: str, hypothesis: str, before_ref: str, after_ref: str, metric_sql: str, higher_is_better: bool, baseline_value: int }
  type MeasuredIn = { ok: bool, status: int, v: int, d: str }
  type RebaseIn = { baseline_value: int }
  type VerdictIn = { note: str }

  pure val record: RecordDecl = { name: "Experiment", status: "status" }
  pure val moves: List[MoveDecl[Phase]] = [
    { name: "open", from: FirstMove },
    { name: "measure", from: Statuses([Running, Kept, RolledBack]) },
    { name: "measured", from: Statuses([Running, Kept, RolledBack]) },
    { name: "measure_lost", from: Statuses([Running, Kept, RolledBack]) },
    { name: "rebase", from: Statuses([Running]) },
    { name: "keep", from: Statuses([Running]) },
    { name: "roll_back", from: Statuses([Running]) },
  ]
  pure val timers: List[TimerDecl] = [
    { name: "remeasure", fires: "measure", when: WaitFor(minutes(30)) },
  ]
  pure val marks: List[Mark] = [
    Indexed("app_id"),
    MoveSays({ move: "open", says: "Open an experiment: a change to one app and the DEN query that says whether it helped." }),
    MoveSays({ move: "measure", says: "Run its metric query now." }),
    MoveSays({ move: "measured", says: "DEN answered the metric query." }),
    MoveSays({ move: "measure_lost", says: "The metric query got no answer." }),
    MoveSays({ move: "rebase", says: "Set the baseline the change is compared with." }),
    MoveSays({ move: "keep", says: "Keep the change: the metric says it helped." }),
    MoveSays({ move: "roll_back", says: "Roll the change back: the metric says it did not help." }),
    StatusSays({ status: "Running", says: "Running" }),
    StatusSays({ status: "Kept", says: "Kept" }),
    StatusSays({ status: "RolledBack", says: "Rolled back" }),
    FieldSays({ field: "app_id", says: "App" }),
    FieldSays({ field: "hypothesis", says: "Hypothesis" }),
    FieldSays({ field: "before_ref", says: "Before" }),
    FieldSays({ field: "after_ref", says: "After" }),
    FieldSays({ field: "metric_sql", says: "Metric query" }),
    FieldSays({ field: "higher_is_better", says: "Higher is better" }),
    FieldSays({ field: "baseline_value", says: "Baseline" }),
    FieldSays({ field: "live_value", says: "Live value" }),
    FieldSays({ field: "window_summary", says: "What the window shows" }),
    FieldSays({ field: "verdict_note", says: "Why" }),
  ]
  pure val den_paths: ModulePaths = { applied: ["measured"], failed: ["measure_lost"], unknown: ["measure_lost"], refused: ["measure_lost"] }

  pure def keep_list(xs: List[int], v: int): List[int] = if (xs.length() >= 48) xs.tail().append(v) else xs.append(v)

  pure def open_guard(i: OpenIn, c: Ctx): bool = and {
    require(i.title != "", "An experiment has a title."),
    require(i.metric_sql != "", "An experiment has a DEN query that measures it."),
  }
  pure def open_apply(i: OpenIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      status: Running, app_id: i.app_id, title: i.title, hypothesis: i.hypothesis, before_ref: i.before_ref, after_ref: i.after_ref,
      metric_sql: i.metric_sql, higher_is_better: i.higher_is_better, baseline_value: i.baseline_value, live_value: 0, window_summary: "",
      history: [], ok: true, error: "", checking: true, measures: 0,
      opened_at: c.now, measured_at: c.now, decided_at: c.now, verdict_note: "",
    },
    follow: [RunModule({ mod: "den_door", input: { sql: i.metric_sql }, paths: den_paths })],
  }
  pure def measure_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def measure_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, checking: true },
    follow: [RunModule({ mod: "den_door", input: { sql: t.metric_sql }, paths: den_paths })],
  }
  pure def measured_guard(t: Row, i: MeasuredIn, c: Ctx): bool = require(by_module_answer(c), "Only DEN's answer measures an experiment.")
  pure def measured_apply(t: Row, i: MeasuredIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    val next_status = t.status
    {
      next: {
        ...t,
        live_value: if (i.ok) i.v else t.live_value,
        window_summary: if (i.ok) i.d else t.window_summary,
        history: if (i.ok) keep_list(t.history, i.v) else t.history,
        ok: i.ok, error: if (i.ok) "" else if (t.status == RolledBack and i.d == "") t.error else i.d, checking: false,
        measures: if (i.ok) t.measures + 1 else t.measures,
        measured_at: c.now,
      },
      follow: if (next_status == Running) [ArmTimer({ timer: "remeasure", input: DoMeasure(Nothing) })] else [],
    }
  }
  pure def measure_lost_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_module_answer(c), "Only DEN's answer measures an experiment.")
  pure def measure_lost_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    val next_status = t.status
    {
      next: { ...t, ok: false, error: "DEN gave no answer.", checking: false, measured_at: c.now },
      follow: if (next_status == Running) [ArmTimer({ timer: "remeasure", input: DoMeasure(Nothing) })] else [],
    }
  }
  pure def rebase_guard(t: Row, i: RebaseIn, c: Ctx): bool = true
  pure def rebase_apply(t: Row, i: RebaseIn, c: Ctx): Move[Row, Do, Msg, Ask] = { next: { ...t, baseline_value: i.baseline_value }, follow: [] }
  pure def keep_guard(t: Row, i: VerdictIn, c: Ctx): bool = and {
    require(t.measures >= 1, "Measure an experiment at least once before its verdict."),
    require(i.note != "", "A verdict says why."),
  }
  pure def keep_apply(t: Row, i: VerdictIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: Kept, verdict_note: i.note, decided_at: c.now },
    follow: [CancelTimer("remeasure")],
  }
  pure def roll_back_guard(t: Row, i: VerdictIn, c: Ctx): bool = and {
    require(t.measures >= 1 or t.error != "", "Measure the experiment or record a measurement error before rolling it back."),
    require(i.note != "", "A verdict says why."),
  }
  pure def roll_back_apply(t: Row, i: VerdictIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, status: RolledBack, verdict_note: i.note, decided_at: c.now },
    follow: [CancelTimer("remeasure")],
  }

  val decided_was_measured: bool = rule(every(experiment_record_rows, e => e.status == Running or e.measures >= 1 or (e.status == RolledBack and e.error != "")), "Keeping requires a measurement. Rolling back requires a measurement or a recorded error.")
  // temper:generated begin
  // temper:generated end
}

module signal_record {
  import temper.* from "./temper"

  type SignalId = Id
  type Phase = Fresh | Seen | Dismissed
  type Row = {
    status: Phase, kind: str, category: str, title: str, app_id: str, severity: int,
    count: int, detail: str, samples: List[str], source: str, link: str,
  }
  type Msg = NoMsgs
  type Ask = NoAsks
  type HappenedIn = { kind: str, category: str, title: str, app_id: str, severity: int, detail: str, source: str, link: str }

  pure val record: RecordDecl = { name: "Signal", status: "status" }
  pure val moves: List[MoveDecl[Phase]] = [
    { name: "happened", from: Opening([Fresh, Seen, Dismissed]) },
    { name: "seen", from: Statuses([Fresh]) },
    { name: "dismiss", from: Statuses([Fresh, Seen]) },
  ]
  pure val initial: Row = {
    status: Fresh, kind: "", category: "", title: "", app_id: "", severity: 0,
    count: 0, detail: "", samples: [], source: "", link: "",
  }
  pure val marks: List[Mark] = [
    Indexed("category"),
    Indexed("kind"),
    Indexed("app_id"),
    MoveSays({ move: "happened", says: "Something happened again: it joins this card." }),
    MoveSays({ move: "seen", says: "Mark it seen." }),
    MoveSays({ move: "dismiss", says: "Take it off the feed until it happens again." }),
    StatusSays({ status: "Fresh", says: "New" }),
    StatusSays({ status: "Seen", says: "Seen" }),
    StatusSays({ status: "Dismissed", says: "Dismissed" }),
    FieldSays({ field: "count", says: "Times it happened" }),
    FieldSays({ field: "samples", says: "Latest ones" }),
    FieldSays({ field: "severity", says: "Severity" }),
  ]

  pure def keep5(xs: List[str], v: str): List[str] = if (xs.length() >= 5) xs.tail().append(v) else xs.append(v)

  pure def happened_guard(t: Row, i: HappenedIn, c: Ctx): bool = and {
    require(i.kind != "" and i.title != "", "A signal names its kind and says what happened."),
    require(i.severity >= 0 and i.severity <= 3, "A signal's severity is between zero and three."),
  }
  pure def happened_apply(t: Row, i: HappenedIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      ...t,
      status: Fresh, kind: i.kind, category: i.category, title: i.title,
      app_id: if (i.app_id != "") i.app_id else t.app_id,
      severity: if (i.severity > t.severity) i.severity else t.severity,
      count: t.count + 1, detail: i.detail, samples: keep5(t.samples, i.detail), source: i.source,
      link: if (i.link != "") i.link else t.link,
    },
    follow: [],
  }
  pure def seen_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def seen_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = { next: { ...t, status: Seen }, follow: [] }
  pure def dismiss_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def dismiss_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = { next: { ...t, status: Dismissed }, follow: [] }

  val signal_severity_in_range: bool = rule(every(signal_record_rows, s => s.severity >= 0 and s.severity <= 3), "A signal's severity is between zero and three.")
  val signal_count_never_negative: bool = rule(every(signal_record_rows, s => s.count >= 0), "A signal never counts below zero.")
  // temper:generated begin
  // temper:generated end
}

module stellwerk {
  import temper.* from "./temper"
  import composite_record as composite_record
  import monitor_record as monitor_record
  import alert_record as alert_record
  import investigation_record as investigation_record
  import experiment_record as experiment_record
  import signal_record as signal_record

  type DenIn = { sql: str }
  type DenOut = { ok: bool, status: int, v: int, d: str }
  type TriageIn = { title: str, area: str, value: int, threshold: int, evidence: str, calib: str }
  type TriageOut = { ok: bool, real: bool, severity: int, summary: str, model: str }
  type PageIn = { title: str, area: str, severity: int, summary: str, evidence: str }
  type PageOut = { ok: bool, status: int, note: str }
  type InvestigateIn = { title: str, area: str, evidence: str, summary: str }
  type DispatchOut = { ok: bool, status: int, run_id: str, error: str }

  pure val doors: List[DoorDecl] = [
    DestinationDoor({
      name: "den", deadline: seconds(60), honours_keys: true, may_carry_personal_data: false,
      keeps_keys_for: None, status_query: None, at_most_once: false,
      middleware: Some("door_sign"),
      params: [{ name: "k0", value: "datadog_api_key" }, { name: "h0", value: "dd-api-key" }, { name: "p0", value: "" }],
      keys: ["datadog_api_key"],
      reach: ReachEndpoint({ scheme: SecureHttp, host: "den.datadoghq.com", port: 443, path_prefix: "/", streamed: None }),
    }),
    KeyDoor({ name: "datadog_api_key" }),
    DestinationDoor({
      name: "dd_events", deadline: seconds(30), honours_keys: true, may_carry_personal_data: false,
      keeps_keys_for: None, status_query: None, at_most_once: false,
      middleware: Some("door_sign"),
      params: [{ name: "k0", value: "datadog_api_key" }, { name: "h0", value: "dd-api-key" }, { name: "p0", value: "" }],
      keys: ["datadog_api_key"],
      reach: ReachEndpoint({ scheme: SecureHttp, host: "api.datadoghq.com", port: 443, path_prefix: "/api/v1/", streamed: None }),
    }),
    DestinationDoor({
      name: "jev", deadline: seconds(30), honours_keys: true, may_carry_personal_data: false,
      keeps_keys_for: None, status_query: None, at_most_once: false,
      middleware: Some("door_sign"),
      params: [{ name: "k0", value: "jev_key" }, { name: "h0", value: "authorization" }, { name: "p0", value: "Bearer " }],
      keys: ["jev_key"],
      reach: ReachEndpoint({ scheme: SecureHttp, host: "api.typesafe.ai", port: 443, path_prefix: "/v1/", streamed: None }),
    }),
    KeyDoor({ name: "jev_key" }),
    KeyDoor({ name: "tensorlake_key" }),
    KeyDoor({ name: "codex_auth_json" }),
    KeyDoor({ name: "temper_node" }),
    KeyDoor({ name: "temper_tenant" }),
    KeyDoor({ name: "temper_app" }),
    KeyDoor({ name: "run_pass_investigator" }),
    DestinationDoor({
      name: "tensorlake", deadline: seconds(90), honours_keys: true, may_carry_personal_data: false,
      keeps_keys_for: None, status_query: None, at_most_once: false,
      middleware: Some("door_auth"),
      params: [{ name: "k0", value: "tensorlake_key" }, { name: "h0", value: "authorization" }, { name: "p0", value: "Bearer " }],
      keys: ["tensorlake_key"],
      reach: ReachEndpoint({ scheme: SecureHttp, host: "api.tensorlake.ai", port: 443, path_prefix: "/", streamed: None }),
    }),
    DestinationDoor({
      name: "agent_investigator", deadline: seconds(120), honours_keys: true, may_carry_personal_data: true,
      keeps_keys_for: None, status_query: None, at_most_once: false,
      middleware: Some("door_auth"),
      params: [
        { name: "k0", value: "tensorlake_key" }, { name: "h0", value: "authorization" }, { name: "p0", value: "Bearer " },
        { name: "e0", value: "codex_auth_json" }, { name: "ev0", value: "CODEX_AUTH_JSON" },
        { name: "e1", value: "temper_node" }, { name: "ev1", value: "TEMPER_NODE" },
        { name: "e2", value: "temper_tenant" }, { name: "ev2", value: "TEMPER_TENANT" },
        { name: "e3", value: "temper_app" }, { name: "ev3", value: "TEMPER_APP" },
        { name: "e4", value: "run_pass_investigator" }, { name: "ev4", value: "TEMPER_RUN_PASS" },
        { name: "e5", value: "datadog_api_key" }, { name: "ev5", value: "DD_API_KEY" },
      ],
      keys: ["tensorlake_key", "codex_auth_json", "temper_node", "temper_tenant", "temper_app", "run_pass_investigator", "datadog_api_key"],
      reach: ReachEndpoint({ scheme: SecureHttp, host: "sandbox.tensorlake.ai", port: 443, path_prefix: "/api/v1/", streamed: None }),
    }),
    KeyDoor({ name: "hook_feed" }),
    KeyDoor({ name: "hook_datadog" }),
    RouteDoor({
      name: "feed",
      path: "/feed",
      verifier: SignedBody({ digest: HmacSha256, prefix: "sha256=", signed_time: None }),
      key: "hook_feed",
      header: "x-pulse-signature",
      event_id: Some(FromBody("/event_id")),
      moves: [{
        when: [], move: "happened", id: FromBody("/group"),
        inputs: [
          { field: "kind", part: FromBody("/kind") }, { field: "category", part: FromBody("/category") },
          { field: "title", part: FromBody("/title") }, { field: "app_id", part: FromBody("/app_id") },
          { field: "severity", part: FromBody("/severity") }, { field: "detail", part: FromBody("/detail") },
          { field: "source", part: FromBody("/source") }, { field: "link", part: FromBody("/link") },
        ],
      }],
    }),
    RouteDoor({
      name: "datadog",
      path: "/datadog",
      verifier: SharedToken,
      key: "hook_datadog",
      header: "x-pulse-token",
      event_id: Some(FromBody("/event_id")),
      moves: [{
        when: [], move: "happened", id: FromBody("/group"),
        inputs: [
          { field: "kind", part: FromBody("/kind") }, { field: "category", part: FromBody("/category") },
          { field: "title", part: FromBody("/title") }, { field: "app_id", part: FromBody("/app_id") },
          { field: "severity", part: FromBody("/severity") }, { field: "detail", part: FromBody("/detail") },
          { field: "source", part: FromBody("/source") }, { field: "link", part: FromBody("/link") },
        ],
      }],
    }),
  ]
  pure val modules: List[ModuleDecl] = [
    { name: "den_door", source_hash: "@den_door.rs", form: CallingModule(["den"]), input: "DenIn", answer: "DenOut", constraints: [] },
    { name: "triage_door", source_hash: "@triage_door.rs", form: CallingModule(["jev"]), input: "TriageIn", answer: "TriageOut", constraints: [] },
    { name: "s2_dispatch", source_hash: "@s2_dispatch.rs", form: CallingModule(["tensorlake", "agent_investigator"]), input: "InvestigateIn", answer: "DispatchOut", constraints: [] },
    { name: "door_auth", source_hash: "@door_auth.rs", form: SigningModule, input: "", answer: "", constraints: [] },
    { name: "page_door", source_hash: "@page_door.rs", form: CallingModule(["dd_events"]), input: "PageIn", answer: "PageOut", constraints: [] },
    { name: "door_sign", source_hash: "@door_sign.rs", form: SigningModule, input: "", answer: "", constraints: [] },
  ]
  pure val roles: List[str] = ["owner"]
  pure val agent_kinds: List[str] = ["investigator"]
  pure val statements: List[Statement] = [
    { decide: Permit, who: HasRole("owner"), what: ChangesOfApp(AppPropose), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ChangesOfApp(AppDeploy), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ChangesOfApp(AppGiveGrant), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ChangesOfApp(AppTakeGrant), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ChangesOfApp(AppWriteVaultKey), when: Always },
    { decide: Permit, who: HasRole("owner"), what: MovesOf({ record: "Monitor", moves: ["add", "run", "heard", "heard_lost", "settle", "report_firing", "report_quiet", "judged", "mute", "unmute", "tune", "claim"] }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: MovesOf({ record: "Composite", moves: ["add", "kid_fired", "kid_cleared", "settle", "verdict", "mute", "unmute", "tune"] }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ReadsOf({ record: "Composite", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ReadsOf({ record: "Monitor", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: MovesOf({ record: "Alert", moves: ["open", "open_composite", "triaged", "triage_lost", "investigate", "cause_found", "mark_real", "mark_noise", "snooze", "resolve", "paged", "page_lost"] }), when: Always },
    { decide: Permit, who: CallerAgentOfKind("investigator"), what: MovesOf({ record: "Alert", moves: ["cause_found"] }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ReadsOf({ record: "Alert", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: MovesOf({ record: "Investigation", moves: ["begin", "found", "stuck", "lost", "dig_again", "dispatched", "dispatch_failed", "timed_out"] }), when: Always },
    { decide: Permit, who: CallerAgentOfKind("investigator"), what: MovesOf({ record: "Investigation", moves: ["found", "stuck"] }), when: Always },
    { decide: Permit, who: CallerAgentOfKind("investigator"), what: ReadsOf({ record: "Investigation", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAgentOfKind("investigator"), what: ReadsOf({ record: "Alert", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAgentOfKind("investigator"), what: ReadsOf({ record: "Monitor", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ReadsOf({ record: "Investigation", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: MovesOf({ record: "Monitor", moves: ["register", "scope", "pace"] }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: MovesOf({ record: "Experiment", moves: ["open", "measure", "measured", "measure_lost", "rebase", "keep", "roll_back"] }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ReadsOf({ record: "Experiment", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerApp, what: MovesOf({ record: "Monitor", moves: ["judged"] }), when: Always },
    { decide: Permit, who: CallerApp, what: MovesOf({ record: "Composite", moves: ["kid_fired", "kid_cleared", "verdict"] }), when: Always },
    { decide: Permit, who: CallerApp, what: MovesOf({ record: "Alert", moves: ["open", "open_composite"] }), when: Always },
    { decide: Permit, who: CallerApp, what: MovesOf({ record: "Investigation", moves: ["begin"] }), when: Always },
    { decide: Permit, who: CallerHook, what: MovesOf({ record: "Signal", moves: ["happened"] }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: MovesOf({ record: "Signal", moves: ["happened", "seen", "dismiss"] }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ReadsOf({ record: "Signal", fields: AllFields }), when: Always },
  ]
  // temper:generated begin
  // temper:generated end
}

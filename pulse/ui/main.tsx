import { start, useRecords, useRecord, moveMany, add, move, can, ago, open } from "@katagami/app";
import { Routes, Route, Link, Navigate, useParams, useLocation } from "react-router";
import { useState, useRef, useLayoutEffect } from "react";
import links from "./links.json";
import "./app.css";

declare const katagami: any;

const OPEN = ["triaging", "judged", "investigating", "found", "real"];
const DONE = ["resolved", "noise", "snoozed"];
const MACHINE = "claim heard heard_lost judged settle report_firing report_quiet kid_fired kid_cleared verdict measured measure_lost cause_found";
const LOUD = ["firing", "escalated", "tipped", "real", "investigating", "triaging", "stuck", "rolled_back", "rolledback"];
const CALM = ["running", "kept", "found"];
const SEVERITY = ["Harmless", "Minor", "Affects people", "Outage"];

type Tone = "sky" | "peach" | "stone";
type Bucket = "active" | "noise" | "closed";
type AlertState = { key: string; label: string; tone: Tone; bucket: Bucket };

function opt(v: any): string {
  if (typeof v === "string") return v;
  if (v && typeof v === "object") return String(v.Some ?? v.some ?? v.value ?? "");
  return "";
}

function nums(v: any): number[] {
  let a: any = v;
  if (typeof v === "string") {
    try { a = JSON.parse(v); } catch { a = []; }
  }
  return Array.isArray(a) ? a.map(Number).filter((n) => Number.isFinite(n)) : [];
}

function list(v: any): string[] {
  let a: any = v;
  if (typeof v === "string") {
    try { a = JSON.parse(v); } catch { a = v ? v.split(",") : []; }
  }
  return Array.isArray(a) ? a.map(String) : [];
}

function rows(detail: string) {
  return String(detail || "").split(", ").map((s) => s.trim()).filter(Boolean);
}

function place(thing: string, p: string) {
  return katagami.label(thing, "place", p) || p;
}

function reach(thing: string, record: string) {
  return (el: HTMLElement | null) => {
    if (el) katagami.reach(el, { thing, record });
  };
}

function trace(id: string) {
  return `${links.trace}${id}`;
}

function appUrl(id: string) {
  return links.app.replace("app-id", id);
}

function useOne(thing: string, id: string) {
  const one = useRecord(thing, id);
  const many = useRecords(thing, { limit: 50, order: "moved" });
  return one || many.find((r: any) => r.id === id) || null;
}

function useInvMap() {
  const all = useRecords("investigation", { limit: 100, order: "moved" });
  const map = new Map<string, any>();
  for (const r of all) map.set(r.id, r);
  return map;
}

function fmt(v: number) {
  if (!Number.isFinite(v)) return "–";
  if (Math.abs(v) >= 1000) return Math.round(v).toLocaleString("en-US");
  return String(+v.toFixed(2));
}

function pct(v: string | number) {
  const n = Number(v);
  if (!Number.isFinite(n)) return "–";
  return `${Math.round(n * 100)}%`;
}

function formatModel(m: string) {
  const s = String(m || "").trim();
  if (!s) return "System 2";
  if (s === "codex") return "Codex";
  if (s.startsWith("jev-")) return `Jev ${s.slice(4)}`;
  if (s.includes("claude-sonnet")) return "Claude Sonnet";
  if (s.includes("claude-opus")) return "Claude Opus";
  if (s.includes("claude-haiku")) return "Claude Haiku";
  return s;
}

function cap(s: string) {
  const t = String(s || "").trim();
  return t ? t[0].toUpperCase() + t.slice(1) : "";
}

function isRawDump(text: string) {
  const t = String(text || "").trim();
  return !t || t.startsWith("{") || t.startsWith("[");
}

function minutes(m: number) {
  if (m === 0) return "now";
  if (m < 120) return `${m} min ago`;
  return `${+(m / 60).toFixed(1)} h ago`;
}

function tick(m: number) {
  if (m === 0) return "now";
  if (m < 120) return `−${m}m`;
  return `−${+(m / 60).toFixed(1)}h`;
}

function jev(f: any) {
  const m = /real ([\d.]+), investigate ([\d.]+), severity ([\d.]+) of 3/.exec(String(f.s1_summary || ""));
  if (!m) return null;
  const sevIdx = Math.min(3, Math.max(0, Number(f.s1_severity) || 0));
  return { real: m[1], investigate: m[2], severity: m[3], label: SEVERITY[sevIdx] };
}

function severityText(f: any) {
  if (!f.s1_done) return "";
  const idx = Math.min(3, Math.max(0, Number(f.s1_severity) || 0));
  return idx >= 1 ? SEVERITY[idx] : "";
}

function alertState(a: any, inv?: any): AlertState {
  const p = String(a?.place || "");
  const f = a?.fields || {};
  const ip = String(inv?.place || "");
  if (p === "resolved") return { key: "resolved", label: "Resolved", tone: "stone", bucket: "closed" };
  if (p === "noise") return { key: "noise", label: "Dismissed", tone: "stone", bucket: "closed" };
  if (p === "snoozed") return { key: "snoozed", label: "Snoozed", tone: "stone", bucket: "closed" };
  if (p === "triaging") return { key: "triaging", label: "Triaging", tone: "stone", bucket: "active" };
  if (p === "real") return { key: "real", label: "Confirmed real", tone: "peach", bucket: "active" };
  if (ip === "digging") return { key: "investigating", label: "Investigating", tone: "peach", bucket: "active" };
  if (p === "found" || (p === "investigating" && ip === "found")) return { key: "found", label: "Root cause found", tone: "sky", bucket: "active" };
  if (p === "investigating" && ip === "stuck") return { key: "stuck", label: "Needs review", tone: "peach", bucket: "active" };
  if (p === "investigating") return { key: "investigating", label: "Investigating", tone: "peach", bucket: "active" };
  if (p === "judged" && f.s1_done && !f.s1_real) return { key: "likely_noise", label: "Likely noise", tone: "stone", bucket: "noise" };
  if (p === "judged" && f.s1_done && f.s1_real) return { key: "attention", label: "Needs attention", tone: "peach", bucket: "active" };
  return { key: "review", label: "Needs review", tone: "peach", bucket: "active" };
}

function alertSummary(a: any, inv?: any): string {
  const f = a?.fields || {};
  const i = inv?.fields || {};
  if (inv?.place === "found" && !isRawDump(i.root_cause)) return String(i.root_cause).trim();
  if (inv?.place === "digging") return "Codex is investigating recent telemetry in DEN.";
  if (inv?.place === "stuck") {
    if (!isRawDump(i.findings)) return String(i.findings).trim();
    return "Automated investigation could not isolate a single cause.";
  }
  const j = jev(f);
  if (f.s1_done) {
    if (!j && !isRawDump(f.s1_summary)) return String(f.s1_summary).trim();
    if (!f.s1_real) return "System 1 flagged this as likely background noise.";
    const sev = severityText(f);
    return sev ? `System 1 flagged this as real (${sev.toLowerCase()}).` : "System 1 flagged this as real.";
  }
  if (a?.place === "triaging") return "System 1 is evaluating the trigger evidence.";
  return "Automatic triage did not return a verdict. Ready for manual review.";
}

function cleanEvidence(text: string) {
  return rows(text).map((item) => item.replace(/\sx(\d+)$/, " ($1×)"));
}

function Pill({ thing, p }: { thing: string; p: string }) {
  const tone: Tone = LOUD.includes(p) ? "peach" : CALM.includes(p) ? "sky" : "stone";
  return <span className={`cx-pill cx-pill-${tone}`}>{place(thing, p)}</span>;
}

function StatusPill({ label, tone }: { label: string; tone: Tone }) {
  return <span className={`cx-pill cx-pill-${tone}`}>{label}</span>;
}

function useWidth() {
  const ref = useRef<HTMLDivElement>(null);
  const [w, setW] = useState(0);
  useLayoutEffect(() => {
    const el = ref.current;
    if (!el) return;
    setW(el.clientWidth);
    const ro = new ResizeObserver(([e]) => setW(Math.round(e.contentRect.width)));
    ro.observe(el);
    return () => ro.disconnect();
  }, []);
  return [ref, w] as const;
}

function ticks(lo: number, hi: number) {
  const raw = (hi - lo || 1) / 4;
  const p = Math.pow(10, Math.floor(Math.log10(raw)));
  const s = [1, 2, 2.5, 5, 10].map((k) => k * p).find((x) => x >= raw) || raw;
  const out: number[] = [];
  for (let v = Math.floor(lo / s) * s; v <= Math.ceil(hi / s) * s + s / 1e6; v += s) out.push(+v.toFixed(6));
  return out;
}

function Chart({ values, threshold, above, unit, step = 5, height = 210, line }: { values: number[]; threshold?: number; above?: boolean; unit: string; step?: number; height?: number; line?: string }) {
  const [ref, w] = useWidth();
  const [hi, setHi] = useState<number | null>(null);
  const n = values.length;
  const L = 44, R = 16, T = 16, B = 28;
  const W = Math.max(w, 240);
  const H = height;
  const has = threshold !== undefined && Number.isFinite(threshold);
  const top = Math.max(...values, has ? threshold! : 0, 1) * 1.12;
  const ys = ticks(Math.min(0, ...values), top);
  const y0 = ys[0], y1 = ys[ys.length - 1];
  const x = (i: number) => L + (n <= 1 ? W - L - R : (i / (n - 1)) * (W - L - R));
  const y = (v: number) => T + (1 - (v - y0) / (y1 - y0 || 1)) * (H - T - B);
  const every = Math.max(1, Math.ceil(n / 6));
  const path = values.map((v, i) => `${i ? "L" : "M"}${x(i).toFixed(1)},${y(v).toFixed(1)}`).join("");
  const hit = (v: number) => has && (above ? v >= threshold! : v <= threshold!);
  const pick = (e: React.PointerEvent<SVGRectElement>) => {
    const box = e.currentTarget.getBoundingClientRect();
    const i = Math.round(((e.clientX - box.left) / box.width) * (n - 1));
    setHi(Math.min(n - 1, Math.max(0, i)));
  };
  const k = hi ?? n - 1;
  return (
    <div className="chart" ref={ref}>
      {n === 0 ? <p className="cx-muted-txt empty">No readings yet.</p> : w > 0 && (
        <svg width={W} height={H} role="img" aria-label={`${line || unit}: latest ${fmt(values[n - 1])} ${unit}`}>
          {ys.map((t) => (
            <g key={t}>
              <line className="c-grid" x1={L} x2={W - R} y1={y(t)} y2={y(t)} />
              <text className="c-tick" x={L - 8} y={y(t) + 4} textAnchor="end">{fmt(t)}</text>
            </g>
          ))}
          {values.map((_, i) => ((n - 1 - i) % every === 0 ? (
            <text key={i} className="c-tick" x={x(i)} y={H - 8} textAnchor={i === n - 1 ? "end" : "middle"}>{tick((n - 1 - i) * step)}</text>
          ) : null))}
          {has && (
            <g>
              <line className="c-limit" x1={L} x2={W - R} y1={y(threshold!)} y2={y(threshold!)} />
              <text className="c-limit-txt" x={L + 6} y={y(threshold!) - 6}>{above ? "fires at or above" : "fires at or below"} {fmt(threshold!)}</text>
            </g>
          )}
          <path className="c-area" d={`${path}L${x(n - 1).toFixed(1)},${y(y0)}L${x(0).toFixed(1)},${y(y0)}Z`} />
          <path className="c-line" d={path} />
          {values.map((v, i) => (hit(v) ? <circle key={i} className="c-hit" cx={x(i)} cy={y(v)} r={3} /> : null))}
          <line className="c-rule" x1={x(k)} x2={x(k)} y1={T} y2={H - B} />
          <circle className="c-dot" cx={x(k)} cy={y(values[k])} r={4.5} />
          <g transform={`translate(${Math.min(Math.max(x(k), L + 70), W - R - 70)},${T + 2})`}>
            <rect className="c-tip" x={-68} y={-2} width={136} height={22} rx={4} />
            <text className="c-tip-txt" x={0} y={13} textAnchor="middle">{fmt(values[k])}{unit ? ` ${unit}` : ""} · {minutes((n - 1 - k) * step)}</text>
          </g>
          <rect className="c-catch" x={L} y={T} width={W - L - R} height={H - T - B} onPointerMove={pick} onPointerLeave={() => setHi(null)} />
        </svg>
      )}
    </div>
  );
}

function Bars({ items, limit, unit, onPick }: { items: { name: string; value: number; sub?: string }[]; limit?: number; unit: string; onPick?: (name: string) => void }) {
  const max = Math.max(...items.map((i) => i.value), limit ? limit * 1.2 : 0, 1);
  return (
    <ul className="bars">
      {items.map((i) => (
        <li key={i.name} className={limit && i.value >= limit ? "bar-row hot" : "bar-row"}>
          {onPick ? <button type="button" className="cx-link-btn bar-name num" onClick={() => onPick(i.name)}>{i.name}</button> : <span className="bar-name num">{i.name}</span>}
          <span className="bar-track" aria-hidden="true">
            <i style={{ width: `${(i.value / max) * 100}%` }} />
            {limit ? <b style={{ left: `${(limit / max) * 100}%` }} /> : null}
          </span>
          <span className="bar-val num">{fmt(i.value)}{unit}{i.sub ? <small> {i.sub}</small> : null}</span>
        </li>
      ))}
    </ul>
  );
}

function Kpi({ lab, val, sub, to }: { lab: string; val: any; sub?: string; to?: string }) {
  const body = (
    <>
      <span className="cx-kpi-lab">{lab}</span>
      <span className="cx-kpi-val num">{val ?? "–"}</span>
      {sub && <span className="cx-kpi-sub">{sub}</span>}
    </>
  );
  return to ? <Link to={to} className="cx-kpi-cell kpi-link">{body}</Link> : <div className="cx-kpi-cell">{body}</div>;
}

function parsePulse(d: string) {
  const g = (re: RegExp) => {
    const m = re.exec(d);
    return m ? Number(m[1]) : null;
  };
  return { spans: g(/(\d+) spans a minute/), v2: g(/(\d+) apps on V2/), v1: g(/(\d+) apps on V1/), errors: g(/(\d+) errors a minute/) };
}

function useMonitors() {
  return useRecords("monitor", { limit: 50, order: "created" });
}

function ChartPanel({ m, title, unit, note }: { m: any; title: string; unit: string; note: string }) {
  const f = m.fields;
  return (
    <section className="cx-panel">
      <div className="cx-sec-head">
        <div className="cx-title-group"><h2>{title}</h2><Pill thing="monitor" p={m.place} /></div>
        <span className="big num">{fmt(Number(f.value))}<small> {unit}</small></span>
      </div>
      <Chart values={nums(f.history)} threshold={Number(f.threshold)} above={!!f.above} unit={unit} line={title} step={f.fast ? 1 : 5} />
      <p className="cx-ribbon">{note} · <Link to={`/monitor/${m.id}`}>View monitor</Link></p>
    </section>
  );
}

function AlertRow({ a, inv, here }: { a: any; inv?: any; here?: boolean }) {
  const f = a.fields;
  const st = alertState(a, inv);
  const summary = alertSummary(a, inv);
  const sev = severityText(f);
  return (
    <li className={here ? "row here" : "row"} data-thing="alert" data-record={a.id} data-place={a.place} ref={reach("alert", a.id)}>
      <Link to={`/alert/${a.id}`} className="row-link">
        <span className="row-top">
          <span className="row-title">{a.title || f.title}</span>
          <StatusPill label={st.label} tone={st.tone} />
        </span>
        <span className="row-summary">{summary}</span>
        <span className="row-meta">
          {sev && <><span>{sev}</span><span className="meta-sep" aria-hidden="true">·</span></>}
          <span className="num">{fmt(Number(f.value))} vs {fmt(Number(f.threshold))}</span>
          <span className="meta-sep" aria-hidden="true">·</span>
          <span>{ago(a.created_at)}</span>
        </span>
      </Link>
    </li>
  );
}

function Overview() {
  const monitors = useMonitors();
  const by = (slug: string) => monitors.find((m: any) => m.fields.slug === slug);
  const pulse = by("pulse");
  const health = by("node_health");
  const struggles = by("struggles");
  const openAlerts = useRecords("alert", { places: OPEN, limit: 30 });
  const invMap = useInvMap();
  const activeAlerts = openAlerts
    .filter((a: any) => alertState(a, invMap.get(a.id)).bucket === "active")
    .sort((x: any, y: any) => stamp(y.created_at) - stamp(x.created_at));
  const noiseCount = openAlerts.length - activeAlerts.length;
  const [said, setSaid] = useState("");
  const p = parsePulse(String(pulse?.fields.detail || ""));
  const rate = p.spans ? ((p.errors ?? 0) / p.spans) * 1000 : null;
  const runnable = monitors.filter((m: any) => can(m, "run"));
  const refresh = async () => {
    setSaid("Querying DEN…");
    const r = await moveMany("monitor", "run", runnable.map((m: any) => ({ id: m.id, values: {} })));
    setSaid(r.ok ? `Queried ${runnable.length} monitors.` : `Could not refresh. ${r.reason}`);
  };
  const newest = monitors.reduce((t: string, m: any) => (m.moved_at > t ? m.moved_at : t), "");
  const limit = Number(health?.fields.threshold) || 50;
  const services = rows(health?.fields.detail).map((r) => {
    const m = r.match(/^(\S+) (\d+) per thousand of (\d+)$/);
    return m ? { name: m[1], value: Number(m[2]), sub: `of ${Number(m[3]).toLocaleString("en-US")}` } : null;
  }).filter(Boolean) as { name: string; value: number; sub: string }[];
  services.sort((a, b) => b.value - a.value);
  const apps = rows(struggles?.fields.detail).map((r) => {
    const [id, n] = r.split(" ");
    return { name: id, value: Number(n) };
  }).filter((x) => /^[0-9a-z]{6,40}$/.test(x.name));
  return (
    <main className="cx-page">
      <div className="cx-header-row">
        <div>
          <h1 className="cx-title">Overview</h1>
          <p className="cx-sub">Live health across UniKon and Katagami.{newest ? ` Updated ${ago(newest)}.` : ""}</p>
        </div>
        <div className="head-act">
          {said && <span className="cx-ribbon">{said}</span>}
          <k-key onClick={refresh}>Refresh from DEN</k-key>
        </div>
      </div>
      <section className="cx-kpi-strip" aria-label="Platform health">
        <Kpi lab="Active apps" val={pulse ? fmt(Number(pulse.fields.value)) : null} sub={`${p.v2 ?? "–"} on V2 · ${p.v1 ?? "–"} on V1`} />
        <Kpi lab="Spans per minute" val={p.spans == null ? null : fmt(p.spans)} sub="Last 5 minutes" />
        <Kpi lab="Error rate" val={rate == null ? null : `${rate.toFixed(1)}‰`} sub={`${p.errors ?? "–"} errors / min`} />
        <Kpi lab="Active alerts" val={activeAlerts.length} sub={activeAlerts.length ? (noiseCount ? `Plus ${noiseCount} likely noise` : "Needs attention") : "All quiet"} to="/alerts" />
      </section>
      <section className="cx-panel">
        <div className="cx-sec-head">
          <h2>Needs attention</h2>
          <Link to="/alerts" className="cx-link-btn">All alerts</Link>
        </div>
        {activeAlerts.length === 0 ? <p className="cx-muted-txt">Nothing needs attention right now. Every active monitor is quiet.</p> : (
          <ul className="rows">{activeAlerts.slice(0, 6).map((a: any) => <AlertRow key={a.id} a={a} inv={invMap.get(a.id)} />)}</ul>
        )}
      </section>
      <div className="grid-2">
        {pulse && <ChartPanel m={pulse} title="Active apps" unit="apps" note="Apps reporting spans per 5-minute window over the last 2 hours" />}
        {health && <ChartPanel m={health} title="Worst service error rate" unit="‰" note="Errors per thousand spans in the highest-error service (10-minute window)" />}
      </div>
      <div className="grid-2">
        <section className="cx-panel">
          <div className="cx-sec-head"><h2>Errors by service</h2><span className="cx-ribbon">Per thousand spans · threshold {limit}‰</span></div>
          {services.length ? <Bars items={services} limit={limit} unit="‰" /> : <p className="cx-muted-txt">No readings yet.</p>}
        </section>
        <section className="cx-panel">
          <div className="cx-sec-head"><h2>Apps with errors</h2><span className="cx-ribbon">Error spans in the last 15 minutes</span></div>
          {apps.length ? <Bars items={apps} unit="" onPick={(id) => open(appUrl(id))} /> : <p className="cx-muted-txt">No apps are reporting errors.</p>}
        </section>
      </div>
    </main>
  );
}

function AlertActions({ a, inv }: { a: any; inv?: any }) {
  const isOpen = OPEN.includes(a.place);
  const canDigAgain = !!inv && (inv.place === "found" || inv.place === "stuck");
  const canStartDig = a.place === "judged" && !inv;
  if (!isOpen && !canDigAgain) return null;
  return (
    <div className="action-bar">
      {isOpen && <k-key thing="alert" record={a.id} move="resolve">Resolve</k-key>}
      {isOpen && a.place !== "real" && <k-key className="act-secondary" thing="alert" record={a.id} move="mark_real">Confirm real</k-key>}
      {isOpen && a.place !== "real" && <k-key className="act-secondary" thing="alert" record={a.id} move="mark_noise">Dismiss as noise</k-key>}
      {isOpen && <k-key className="act-secondary" thing="alert" record={a.id} move="snooze">Snooze 1h</k-key>}
      {canStartDig && <k-key className="act-secondary" thing="alert" record={a.id} move="investigate">Investigate</k-key>}
      {canDigAgain && <k-key className="act-secondary" thing="investigation" record={inv.id} move="dig_again">Re-investigate</k-key>}
    </div>
  );
}

function AlertDetail({ id, invMap }: { id: string; invMap: Map<string, any> }) {
  const a = useOne("alert", id);
  const inv = invMap.get(id);
  if (!a) return <section className="cx-panel"><p className="cx-muted-txt">Loading alert…</p></section>;
  const f = a.fields;
  const i = inv?.fields;
  const st = alertState(a, inv);
  const j = jev(f);
  const sev = severityText(f);
  const monitorId = opt(f.monitor);
  const compositeId = opt(f.composite);
  const evItems = cleanEvidence(f.evidence);
  const hasInvFinding = !!inv && inv.place === "found" && !isRawDump(i?.root_cause);
  const hasExtraFindings = !!inv && !isRawDump(i?.findings) && String(i.findings).trim() !== String(i.root_cause || "").trim();
  const hasLinks = !!(i?.app_id || i?.trace_id || monitorId || compositeId);

  return (
    <section className="cx-panel detail" data-thing="alert" data-record={a.id} data-place={a.place}>
      <div className="detail-head">
        <Link to={st.bucket === "closed" ? "/alerts/closed" : st.bucket === "noise" ? "/alerts/noise" : "/alerts"} className="cx-link-btn back">← All alerts</Link>
        <div className="cx-title-group">
          <h2 className="detail-title">{a.title || f.title}</h2>
          <StatusPill label={st.label} tone={st.tone} />
        </div>
        <p className="detail-meta">
          <span>Opened {ago(a.created_at)}</span>
          {sev && <><span className="meta-sep" aria-hidden="true">·</span><span>{sev}</span></>}
          <span className="meta-sep" aria-hidden="true">·</span>
          <span className="num">Reading {fmt(Number(f.value))} (threshold {fmt(Number(f.threshold))})</span>
        </p>
      </div>

      {inv ? (
        <div className="detail-sec" data-thing="investigation" data-record={inv.id} data-place={inv.place}>
          <div className="cx-sec-head">
            <h3>{hasInvFinding ? "What broke" : "Investigation"}</h3>
            <span className="cx-ribbon num">
              {formatModel(i.model)}{Number(i.queries) > 0 ? ` · ${i.queries} DEN ${Number(i.queries) === 1 ? "query" : "queries"}` : ""}
            </span>
          </div>
          {inv.place === "digging" && (
            <p className="prose-quiet">Codex is querying recent DEN traces and logs to isolate the cause.</p>
          )}
          {hasInvFinding && (
            <div className="prose-group">
              <p className="prose">{i.root_cause}</p>
            </div>
          )}
          {hasInvFinding && !isRawDump(i.next_step) && (
            <div className="prose-group">
              <span className="section-label accent">Recommended next step</span>
              <p className="prose">{i.next_step}</p>
            </div>
          )}
          {inv.place === "stuck" && (
            <div className="prose-group">
              <p className="prose-quiet">{!isRawDump(i.findings) ? i.findings : "Automated investigation did not find a conclusive cause."}</p>
            </div>
          )}
          {hasExtraFindings && (
            <details className="disclosure">
              <summary>
                <span>Supporting telemetry</span>
                <span className="disclosure-sub">{Number(i.queries) || 0} queries</span>
              </summary>
              <div className="disclosure-body">
                <p className="prose-quiet">{i.findings}</p>
              </div>
            </details>
          )}
          {hasLinks && (
            <div className="trail">
              {i.app_id && <button type="button" className="cx-link-pill num" onClick={() => open(appUrl(i.app_id))}>Open app {i.app_id} ↗</button>}
              {i.trace_id && <button type="button" className="cx-link-pill" onClick={() => open(trace(i.trace_id))}>View trace ↗</button>}
              {monitorId && <Link to={`/monitor/${monitorId}`} className="cx-link-pill">View monitor →</Link>}
              {compositeId && <Link to={`/composite/${compositeId}`} className="cx-link-pill">View composite →</Link>}
            </div>
          )}
        </div>
      ) : (
        <div className="detail-sec">
          <div className="cx-sec-head">
            <h3>Triage assessment</h3>
            {f.s1_model && <span className="cx-ribbon num">{f.s1_model}</span>}
          </div>
          <p className="prose">{alertSummary(a)}</p>
          {evItems.length > 0 && (
            <div className="prose-group">
              <span className="section-label">Trigger evidence</span>
              <div className="evidence-list">
                {evItems.map((item, idx) => <span key={idx} className="evidence-chip num">{item}</span>)}
              </div>
            </div>
          )}
          {hasLinks && (
            <div className="trail">
              {monitorId && <Link to={`/monitor/${monitorId}`} className="cx-link-pill">View monitor →</Link>}
              {compositeId && <Link to={`/composite/${compositeId}`} className="cx-link-pill">View composite →</Link>}
            </div>
          )}
        </div>
      )}

      <div className="detail-sec">
        <AlertActions a={a} inv={inv} />
      </div>

      {(inv || j) && (
        <div className="detail-sec">
          <details className="disclosure">
            <summary>
              <span>Triage &amp; trigger details</span>
              <span className="disclosure-sub num">
                {f.s1_model ? formatModel(f.s1_model) : "System 1"}{j ? ` · ${pct(j.real)} real` : ""}
              </span>
            </summary>
            <div className="disclosure-body">
              {evItems.length > 0 && (
                <div className="prose-group">
                  <span className="section-label">Trigger evidence</span>
                  <div className="evidence-list">
                    {evItems.map((item, idx) => <span key={idx} className="evidence-chip num">{item}</span>)}
                  </div>
                </div>
              )}
              {j ? (
                <div className="score-row">
                  <span className="score-item"><span>Real</span><strong className="num">{pct(j.real)}</strong></span>
                  <span className="score-item"><span>Investigate</span><strong className="num">{pct(j.investigate)}</strong></span>
                  <span className="score-item"><span>Severity</span><strong className="num">{j.severity} / 3</strong></span>
                  <span className="score-item"><span>Impact</span><strong>{j.label}</strong></span>
                </div>
              ) : (
                <p className="prose-quiet">{!isRawDump(f.s1_summary) ? f.s1_summary : "No System 1 verdict recorded."}</p>
              )}
            </div>
          </details>
        </div>
      )}
    </section>
  );
}

function AlertsPage({ view = "active" }: { view?: Bucket }) {
  const { id = "" } = useParams();
  const openAlerts = useRecords("alert", { places: OPEN, limit: 50 });
  const doneAlerts = useRecords("alert", { places: DONE, limit: 50 });
  const invMap = useInvMap();
  const activeAlerts = openAlerts
    .filter((a: any) => alertState(a, invMap.get(a.id)).bucket === "active")
    .sort((x: any, y: any) => stamp(y.created_at) - stamp(x.created_at));
  const noiseAlerts = openAlerts
    .filter((a: any) => alertState(a, invMap.get(a.id)).bucket === "noise")
    .sort((x: any, y: any) => stamp(y.created_at) - stamp(x.created_at));
  const closedAlerts = [...doneAlerts].sort((x: any, y: any) => stamp(y.created_at) - stamp(x.created_at));
  const effectiveView: Bucket = id
    ? (noiseAlerts.some((a: any) => a.id === id) ? "noise" : closedAlerts.some((a: any) => a.id === id) ? "closed" : view)
    : view;
  const shown = effectiveView === "closed" ? closedAlerts : effectiveView === "noise" ? noiseAlerts : activeAlerts;
  const emptyText =
    effectiveView === "closed" ? "No closed alerts yet." :
    effectiveView === "noise" ? "No alerts flagged as likely noise." :
    "Nothing needs attention right now. Every monitor is quiet.";
  return (
    <main className="cx-page">
      <div className="cx-header-row">
        <div>
          <h1 className="cx-title">Alerts</h1>
          <p className="cx-sub">System 1 filters noise in seconds. System 2 investigates real incidents and surfaces the root cause.</p>
        </div>
        <div className="cx-seg" role="tablist" aria-label="Alert filter">
          <Link role="tab" aria-selected={effectiveView === "active"} className="cx-seg-btn" to="/alerts">
            Active <span className="cx-seg-count num">{activeAlerts.length}</span>
          </Link>
          <Link role="tab" aria-selected={effectiveView === "noise"} className="cx-seg-btn" to="/alerts/noise">
            Likely noise <span className="cx-seg-count num">{noiseAlerts.length}</span>
          </Link>
          <Link role="tab" aria-selected={effectiveView === "closed"} className="cx-seg-btn" to="/alerts/closed">
            Closed <span className="cx-seg-count num">{doneAlerts.length}</span>
          </Link>
        </div>
      </div>
      <div className={id ? "split has" : "split"}>
        <section className="cx-panel list-panel">
          {shown.length === 0 ? <p className="cx-muted-txt">{emptyText}</p> : (
            <ul className="rows">{shown.map((a: any) => <AlertRow key={a.id} a={a} inv={invMap.get(a.id)} here={a.id === id} />)}</ul>
          )}
        </section>
        {id ? <AlertDetail id={id} invMap={invMap} /> : <section className="cx-panel pick"><p className="cx-muted-txt">Select an alert to inspect its root cause and take action.</p></section>}
      </div>
    </main>
  );
}

function useScope() {
  const loc = useLocation();
  return new URLSearchParams(loc.search).get("app") ?? "";
}

function inScope(scope: string, appId: string) {
  return scope === "" || (scope === "platform" ? !appId : appId === scope);
}

function Scopes({ ids, base }: { ids: string[]; base: string }) {
  const scope = useScope();
  const all = [...new Set(ids.filter(Boolean))].sort();
  return (
    <div className="cx-chip-row" role="tablist" aria-label="Scope">
      <Link role="tab" aria-selected={scope === ""} className="cx-chip" to={base}>All</Link>
      <Link role="tab" aria-selected={scope === "platform"} className="cx-chip" to={`${base}?app=platform`}>Platform</Link>
      {all.map((id) => <Link key={id} role="tab" aria-selected={scope === id} className="cx-chip num" to={`${base}?app=${id}`}>{id}</Link>)}
    </div>
  );
}

function MonitorRow({ m, thing }: { m: any; thing: string }) {
  const f = m.fields;
  const isComposite = thing === "composite";
  const threshold = isComposite ? Number(f.need) : Number(f.threshold);
  const above = isComposite ? true : !!f.above;
  return (
    <section className="cx-panel mon" data-thing={thing} data-record={m.id} data-place={m.place} ref={reach(thing, m.id)}>
      <div className="mon-head">
        <Link to={`/${thing}/${m.id}`} className="mon-name">
          <span className="cx-title-group"><span className="row-title">{m.title || f.title}</span><Pill thing={thing} p={m.place} /></span>
          <span className="row-meta">
            <span>{cap(f.area) || "Platform"}</span>
            <span className="meta-sep" aria-hidden="true">·</span>
            <span>{f.app_id ? `app ${f.app_id}` : "Platform"}</span>
            {!isComposite && f.ok === false && <><span className="meta-sep" aria-hidden="true">·</span><span>Query failed</span></>}
          </span>
        </Link>
        <span className="mon-value">
          <span className="big num">{fmt(Number(f.value))}</span>
          <span className="row-meta num">{isComposite ? `${threshold} parts firing` : `fires ${above ? "≥" : "≤"} ${fmt(threshold)}`}</span>
        </span>
      </div>
      {!isComposite && <Chart values={nums(f.history)} threshold={threshold} above={above} unit="" height={150} line={m.title} step={f.fast ? 1 : 5} />}
      {isComposite && <p className="cx-sub">Parts firing now: {list(f.kids).join(", ") || "none"}.</p>}
      <div className="keys">
        {!isComposite && <k-key thing={thing} record={m.id} move="run">Run now</k-key>}
        {m.place === "muted"
          ? <k-key thing={thing} record={m.id} move="unmute">Unmute</k-key>
          : <k-key tone="quiet" thing={thing} record={m.id} move="mute">Mute</k-key>}
      </div>
    </section>
  );
}

function AddMonitor() {
  const [shown, setShown] = useState(false);
  const [v, setV] = useState({ title: "", area: "", slug: "", sql: "", threshold: "1", above: true });
  const [said, setSaid] = useState("");
  if (!can("monitor", "add")) return null;
  if (!shown) return <div className="keys"><k-key onClick={() => setShown(true)}>Add monitor</k-key>{said && <span className="cx-ribbon">{said}</span>}</div>;
  const send = async () => {
    const r = await add("monitor", { title: v.title, area: v.area, slug: v.slug, sql: v.sql, threshold: Number(v.threshold) || 0, above: v.above, me: "new" });
    if (!r.ok) { setSaid(`Not now. ${r.reason}`); return; }
    await move("monitor", r.record.id, "claim", { me: r.record.id });
    setSaid(`Added ${v.title}. It queries DEN every 5 minutes.`);
    setShown(false);
  };
  const set = (k: string) => (e: any) => setV({ ...v, [k]: e.target.value });
  return (
    <section className="cx-panel add">
      <h2 className="detail-title">Add monitor</h2>
      <label data-part="field"><span data-part="label">Name</span><input data-part="input" value={v.title} onChange={set("title")} /></label>
      <label data-part="field"><span data-part="label">Area</span><input data-part="input" value={v.area} onChange={set("area")} /></label>
      <label data-part="field"><span data-part="label">Short name</span><input data-part="input" value={v.slug} onChange={set("slug")} /></label>
      <label data-part="field"><span data-part="label">DEN query (returns one row with v and d)</span><textarea data-part="input" rows={5} value={v.sql} onChange={set("sql")} /></label>
      <label data-part="field"><span data-part="label">Threshold</span><input data-part="input" inputMode="numeric" value={v.threshold} onChange={set("threshold")} /></label>
      <div className="cx-seg" role="radiogroup" aria-label="Trigger direction">
        <button type="button" className="cx-seg-btn" role="radio" aria-selected={v.above} aria-checked={v.above} onClick={() => setV({ ...v, above: true })}>At or above</button>
        <button type="button" className="cx-seg-btn" role="radio" aria-selected={!v.above} aria-checked={!v.above} onClick={() => setV({ ...v, above: false })}>At or below</button>
      </div>
      <div className="keys">
        <k-key tone="accent" onClick={send}>Create monitor</k-key>
        <k-key tone="quiet" onClick={() => setShown(false)}>Cancel</k-key>
      </div>
      {said && <p className="cx-ribbon">{said}</p>}
    </section>
  );
}

function MonitorsPage() {
  const monitors = useMonitors();
  const composites = useRecords("composite", { limit: 10, order: "created" });
  const scope = useScope();
  const shown = monitors.filter((m: any) => inScope(scope, String(m.fields.app_id || "")));
  return (
    <main className="cx-page">
      <div className="cx-header-row">
        <div>
          <h1 className="cx-title">Monitors</h1>
          <p className="cx-sub">Sliding-window DEN queries running every 5 minutes, or every minute for critical alerts.</p>
        </div>
      </div>
      <Scopes ids={monitors.map((m: any) => String(m.fields.app_id || ""))} base="/monitors" />
      <div className="grid-2">
        {shown.map((m: any) => <MonitorRow key={m.id} m={m} thing="monitor" />)}
        {inScope(scope, "") && composites.map((m: any) => <MonitorRow key={m.id} m={m} thing="composite" />)}
      </div>
      <AddMonitor />
    </main>
  );
}

function Calib({ f }: { f: any }) {
  return (
    <div className="cx-kpi-strip four">
      <Kpi lab="Marked real" val={f.real_marks} />
      <Kpi lab="Marked noise" val={f.noise_marks} />
      <Kpi lab="System 1 agreed" val={f.agrees} />
      <Kpi lab="Overruled" val={f.overrules} />
    </div>
  );
}

function MonitorDetail({ thing }: { thing: string }) {
  const { id = "" } = useParams();
  const m = useOne(thing, id);
  if (!m) return <main className="cx-page"><Link to="/monitors" className="cx-link-btn">← All monitors</Link></main>;
  const f = m.fields;
  const isComposite = thing === "composite";
  const threshold = isComposite ? Number(f.need) : Number(f.threshold);
  const above = isComposite ? true : !!f.above;
  return (
    <main className="cx-page" data-thing={thing} data-record={m.id} data-place={m.place}>
      <Link to="/monitors" className="cx-link-btn back">← All monitors</Link>
      <div className="cx-header-row">
        <div>
          <div className="cx-title-group"><h1 className="cx-title">{m.title}</h1><Pill thing={thing} p={m.place} /></div>
          <p className="cx-sub">{f.area} · {f.app_id ? `app ${f.app_id}` : "Platform"} · updated {ago(m.moved_at)}</p>
        </div>
        <span className="mon-value">
          <span className="big num">{fmt(Number(f.value))}</span>
          <span className="row-meta num">{isComposite ? `of ${threshold} parts must fire` : `fires ${above ? "at or above" : "at or below"} ${fmt(threshold)}`}</span>
        </span>
      </div>
      {!isComposite && (
        <section className="cx-panel">
          <Chart values={nums(f.history)} threshold={threshold} above={above} unit="" height={260} line={m.title} step={f.fast ? 1 : 5} />
          {f.ok === false && <p className="cx-neg-txt">Query failed: {f.error}</p>}
          {f.detail && (
            <div className="prose-group">
              <span className="section-label">Latest reading detail</span>
              <p className="prose-quiet num">{f.detail}</p>
            </div>
          )}
        </section>
      )}
      {isComposite && <section className="cx-panel"><p className="prose-quiet">Parts firing now: {list(f.kids).join(", ") || "none"}.</p></section>}
      <Calib f={f} />
      {!isComposite && (
        <section className="cx-panel">
          <span className="section-label">DEN query</span>
          <pre className="sql">{f.sql}</pre>
        </section>
      )}
      <k-moves thing={thing} record={m.id} except={MACHINE}></k-moves>
    </main>
  );
}

function delta(f: any) {
  const d = Number(f.live_value) - Number(f.baseline_value);
  const better = f.higher_is_better ? d > 0 : d < 0;
  return { d, tone: (d === 0 ? "stone" : better ? "sky" : "peach") as Tone, text: `${d > 0 ? "+" : ""}${fmt(d)}` };
}

function Compare({ f }: { f: any }) {
  const n = Number(f.measures) || 0;
  const b = Number(f.baseline_value), l = n ? Number(f.live_value) : 0;
  const max = Math.max(b, l, 1) * 1.1;
  const dl = delta(f);
  return (
    <div className="compare">
      <div className="cmp-row"><span className="row-meta">Baseline</span><span className="bar-track"><i className="base" style={{ width: `${(b / max) * 100}%` }} /></span><span className="bar-val num">{fmt(b)}</span></div>
      <div className="cmp-row"><span className="row-meta">Live</span><span className="bar-track">{n > 0 && <i className={dl.tone} style={{ width: `${(l / max) * 100}%` }} />}</span><span className="bar-val num">{n ? fmt(l) : "Pending"}</span></div>
      <p className="cx-ribbon">{n > 0 && <span className={`cx-pill cx-pill-${dl.tone} num`}>{dl.text}</span>} {f.higher_is_better ? "Higher is better" : "Lower is better"} · {n === 1 ? "1 sample" : `${n} samples`}</p>
    </div>
  );
}

const PHASES = [
  { id: "", label: "All" },
  { id: "running", label: "Running" },
  { id: "kept", label: "Kept" },
  { id: "rolled", label: "Rolled back" },
];

function phaseOf(p: string) {
  return p === "running" || p === "kept" ? p : "rolled";
}

function ExperimentsPage() {
  const all = useRecords("experiment", { limit: 50, order: "moved" });
  const scope = useScope();
  const [phase, setPhase] = useState("");
  const shown = all.filter((e: any) => inScope(scope, String(e.fields.app_id || "")) && (!phase || phaseOf(e.place) === phase));
  return (
    <main className="cx-page">
      <div className="cx-header-row">
        <div>
          <h1 className="cx-title">Experiments</h1>
          <p className="cx-sub">Each running experiment measures its live DEN metric every 30 minutes against its baseline.</p>
        </div>
        <div className="cx-seg" role="tablist" aria-label="Experiment status">
          {PHASES.map((p) => (
            <button key={p.id} type="button" role="tab" aria-selected={phase === p.id} className="cx-seg-btn" onClick={() => setPhase(p.id)}>{p.label}</button>
          ))}
        </div>
      </div>
      <Scopes ids={all.map((e: any) => String(e.fields.app_id || ""))} base="/experiments" />
      {shown.length === 0 ? <section className="cx-panel"><p className="cx-muted-txt">No experiments match this filter.</p></section> : (
        <div className="grid-2">
          {shown.map((e: any) => (
            <section key={e.id} className="cx-panel" data-thing="experiment" data-record={e.id} data-place={e.place} ref={reach("experiment", e.id)}>
              <Link to={`/experiment/${e.id}`} className="mon-name">
                <span className="cx-title-group"><span className="row-title">{e.title || e.fields.title}</span><Pill thing="experiment" p={e.place} /></span>
                <span className="row-meta">
                  <span>{e.fields.app_id ? `app ${e.fields.app_id}` : "Platform"}</span>
                  {e.fields.ok === false && <><span className="meta-sep" aria-hidden="true">·</span><span>Query failed</span></>}
                </span>
              </Link>
              {e.fields.hypothesis && <p className="prose-quiet">{e.fields.hypothesis}</p>}
              <Compare f={e.fields} />
              {e.place === "running" && <div className="keys"><k-key thing="experiment" record={e.id} move="measure">Measure now</k-key></div>}
            </section>
          ))}
        </div>
      )}
    </main>
  );
}

function ExperimentDetail() {
  const { id = "" } = useParams();
  const e = useOne("experiment", id);
  if (!e) return <main className="cx-page"><Link to="/experiments" className="cx-link-btn">← All experiments</Link></main>;
  const f = e.fields;
  return (
    <main className="cx-page" data-thing="experiment" data-record={e.id} data-place={e.place}>
      <Link to="/experiments" className="cx-link-btn back">← All experiments</Link>
      <div className="cx-header-row">
        <div>
          <div className="cx-title-group"><h1 className="cx-title">{e.title}</h1><Pill thing="experiment" p={e.place} /></div>
          <p className="cx-sub">{f.app_id ? `app ${f.app_id}` : "Platform"} · opened {ago(e.created_at)} · measured {ago(new Date(Number(f.measured_at)).toISOString())}</p>
        </div>
      </div>
      <div className="grid-2">
        <section className="cx-panel">
          <div className="cx-sec-head"><h2>Baseline vs live</h2></div>
          <Compare f={f} />
          {f.hypothesis && <div className="prose-group"><span className="section-label">Hypothesis</span><p className="prose-quiet">{f.hypothesis}</p></div>}
          {f.window_summary && <div className="prose-group"><span className="section-label">Window</span><p className="prose-quiet">{f.window_summary}</p></div>}
          {f.verdict_note && <div className="prose-group"><span className="section-label accent">{e.place === "kept" ? "Why it was kept" : "Why it was rolled back"}</span><p className="prose">{f.verdict_note}</p></div>}
        </section>
        <section className="cx-panel">
          <div className="cx-sec-head"><h2>Measurements</h2><span className="cx-ribbon">Dashed line shows baseline</span></div>
          <Chart values={nums(f.history)} threshold={Number(f.baseline_value)} above={!!f.higher_is_better} unit="" step={30} height={210} line={e.title} />
        </section>
      </div>
      {f.ok === false && <p className="cx-neg-txt">Query failed: {f.error}</p>}
      <div className="cx-kpi-strip">
        <Kpi lab="Before" val={f.before_ref || "None"} />
        <Kpi lab="After" val={f.after_ref || "None"} />
        <Kpi lab="Samples" val={f.measures} />
      </div>
      <section className="cx-panel"><span className="section-label">DEN query</span><pre className="sql">{f.metric_sql}</pre></section>
      <k-moves thing="experiment" record={e.id} except={MACHINE}></k-moves>
    </main>
  );
}

const FIELD: Record<string, string> = { a: "App", s: "Service", n: "Operation", c: "Count", mx: "Max ms", ms: "Ms", t: "Trace", m: "Method", e: "Error", r: "Route", p: "Path" };

function parseFindings(text: string) {
  return String(text).split(/\s\|\s/).map((part) => {
    const body = part.trim().replace(/^\{/, "").replace(/\}$/, "");
    const recRows = body ? body.split(/\}\s*\{/).map((rec) => {
      const row: Record<string, string> = {};
      for (const pair of rec.split(/\s*,\s*(?=\w+\s*:)/)) {
        const at = pair.indexOf(":");
        if (at < 0) continue;
        const v = pair.slice(at + 1).trim();
        row[pair.slice(0, at).trim()] = v === "null" ? "" : v;
      }
      return row;
    }) : [];
    const keys = [...new Set(recRows.flatMap((r) => Object.keys(r)))].filter((k) => recRows.some((r) => r[k]));
    return { rows: recRows, keys };
  }).filter((t) => t.rows.length && t.keys.length);
}

function Findings({ text }: { text: string }) {
  const tables = parseFindings(text);
  if (!tables.length) return <p className="prose-quiet">{text}</p>;
  const isNum = (v: string) => /^-?\d+(\.\d+)?$/.test(v);
  return (
    <div className="findings">
      <span className="section-label">Supporting telemetry</span>
      {tables.map((t, i) => (
        <div className="ftable-w" key={i}>
          <table className="ftable">
            <thead><tr>{t.keys.map((k) => <th key={k} className={t.rows.every((r) => !r[k] || isNum(r[k])) ? "r" : ""}>{FIELD[k] || k}</th>)}</tr></thead>
            <tbody>{t.rows.map((r, j) => (
              <tr key={j}>{t.keys.map((k) => {
                const v = r[k] || "";
                const n = v && isNum(v);
                return <td key={k} className={`num${t.rows.every((x) => !x[k] || isNum(x[k])) ? " r" : ""}`}>{n ? fmt(Number(v)) : k === "t" ? v.slice(0, 12) + "…" : v || "–"}</td>;
              })}</tr>
            ))}</tbody>
          </table>
        </div>
      ))}
    </div>
  );
}

function ProbePage() {
  const monitors = useMonitors();
  const digs = useRecords("investigation", { limit: 5, order: "moved" });
  const [pick, setPick] = useState("");
  const m = monitors.find((x: any) => x.id === pick) || monitors[0];
  const inv = digs[0];
  const i = inv?.fields;
  return (
    <main className="cx-page">
      <div className="cx-header-row">
        <div>
          <h1 className="cx-title">Probe</h1>
          <p className="cx-sub">Inspect raw DEN queries, latest monitor responses, and the most recent System 2 investigation.</p>
        </div>
      </div>
      <div className="cx-chip-row" role="tablist" aria-label="Monitors">
        {monitors.map((x: any) => (
          <button key={x.id} type="button" role="tab" aria-selected={!!m && x.id === m.id} className="cx-chip num" onClick={(e) => { setPick(x.id); e.currentTarget.scrollIntoView({ block: "nearest", inline: "nearest" }); }}>{x.fields.slug || x.title}</button>
        ))}
      </div>
      {m && (
        <section className="cx-panel">
          <div className="cx-sec-head">
            <div className="cx-title-group"><h2>{m.title}</h2><Pill thing="monitor" p={m.place} /></div>
            <span className="big num">{fmt(Number(m.fields.value))}</span>
          </div>
          <p className="cx-ribbon num">{m.fields.ok === false ? "Query failed" : "Query healthy"} · checked {ago(m.moved_at)} · fires {m.fields.above ? "≥" : "≤"} {fmt(Number(m.fields.threshold))}</p>
          {m.fields.ok === false && <p className="cx-neg-txt">{m.fields.error}</p>}
          {m.fields.detail && (
            <div className="prose-group">
              <span className="section-label">Latest DEN response</span>
              <p className="prose-quiet num">{m.fields.detail}</p>
            </div>
          )}
          <span className="section-label">DEN query</span>
          <pre className="sql">{m.fields.sql}</pre>
        </section>
      )}
      {inv && (
        <section className="cx-panel">
          <div className="cx-sec-head">
            <div className="cx-title-group"><h2>Latest System 2 investigation</h2><Pill thing="investigation" p={inv.place} /></div>
            <span className="cx-ribbon num">{ago(inv.moved_at)} · {formatModel(i.model)} · {i.queries} DEN queries</span>
          </div>
          {!isRawDump(i.root_cause) && (
            <div className="prose-group">
              <span className="section-label">Root cause</span>
              <p className="prose">{i.root_cause}</p>
            </div>
          )}
          {!isRawDump(i.findings) && <Findings text={i.findings} />}
          <div className="trail">
            <Link to={`/alert/${inv.id}`} className="cx-link-pill">Open alert →</Link>
            {i.trace_id && <button type="button" className="cx-link-pill" onClick={() => open(trace(i.trace_id))}>View trace ↗</button>}
            {i.app_id && <button type="button" className="cx-link-pill num" onClick={() => open(appUrl(i.app_id))}>Open app {i.app_id} ↗</button>}
          </div>
        </section>
      )}
    </main>
  );
}

const KINDS = [
  { id: "", label: "All" },
  { id: "failures", label: "Failures" },
  { id: "apps", label: "Apps" },
  { id: "users", label: "Users" },
];
const CATEGORY: Record<string, string> = { failure: "failures", app: "apps", user: "users", alert: "failures" };
const HOUR = 3600000;

type Card = { key: string; at: number; first: number; cat: string; title: string; count: number; detail: string; samples: string[]; app: string; sev: number; fresh: boolean; to: string; link: string; id: string; thing: string; status?: AlertState };

function stamp(v: any) {
  const t = Date.parse(String(v || ""));
  return Number.isFinite(t) ? t : 0;
}

function useFeed(): Card[] {
  const signals = useRecords("signal", { order: "moved", limit: 200 });
  const alerts = useRecords("alert", { order: "moved", limit: 100 });
  const invMap = useInvMap();
  const cards: Card[] = signals.filter((r: any) => r.place !== "dismissed").map((r: any) => {
    const f = r.fields;
    return {
      key: r.id, id: r.id, thing: "signal", at: stamp(r.moved_at), first: stamp(r.created_at), cat: CATEGORY[f.category] || "other",
      title: r.title || f.title, count: Number(f.count) || 1, detail: String(f.detail || ""), samples: list(f.samples).map(String),
      app: String(f.app_id || ""), sev: Number(f.severity) || 0, fresh: r.place === "fresh", to: "", link: String(f.link || ""),
    };
  });
  const byGroup = new Map<string, Card>();
  for (const a of alerts) {
    const f = a.fields;
    const inv = invMap.get(a.id);
    const st = alertState(a, inv);
    const at = stamp(a.created_at);
    const k = `alert:${f.title}:${Math.floor(at / HOUR)}`;
    const said = alertSummary(a, inv);
    const c = byGroup.get(k);
    if (!c) {
      byGroup.set(k, {
        key: k, id: a.id, thing: "alert", at, first: at, cat: "failures",
        title: f.title || a.title, count: 1, detail: said, samples: [said],
        app: String(inv?.fields?.app_id || ""), sev: Number(f.s1_severity) || 0,
        fresh: st.bucket === "active", to: `/alert/${a.id}`, link: "", status: st,
      });
    } else {
      c.count += 1;
      c.first = Math.min(c.first, at);
      c.sev = Math.max(c.sev, Number(f.s1_severity) || 0);
      c.fresh = c.fresh || st.bucket === "active";
      if (at > c.at) { c.at = at; c.detail = said; c.to = `/alert/${a.id}`; c.id = a.id; c.status = st; if (inv?.fields?.app_id) c.app = String(inv.fields.app_id); }
      if (c.samples.length < 5 && !c.samples.includes(said)) c.samples.push(said);
    }
  }
  return [...cards, ...byGroup.values()].sort((x, y) => y.at - x.at);
}

function dayOf(t: number) {
  const d = new Date(t), now = new Date();
  const same = (a: Date, b: Date) => a.toDateString() === b.toDateString();
  if (same(d, now)) return "Today";
  if (same(d, new Date(now.getTime() - 86400000))) return "Yesterday";
  return d.toLocaleDateString("en-US", { weekday: "long", month: "short", day: "numeric" });
}

function clock(t: number) {
  return t ? new Date(t).toLocaleTimeString("en-US", { hour: "2-digit", minute: "2-digit", hour12: false }) : "–";
}

function FeedCard({ c }: { c: Card }) {
  const [openUp, setOpen] = useState(false);
  const more = c.samples.filter((x) => x && x !== c.detail);
  const tone: Tone = c.sev >= 2 ? "peach" : c.cat === "failures" ? "stone" : "sky";
  return (
    <li className={c.fresh ? "feed-card fresh" : "feed-card"} data-thing={c.thing} data-record={c.id}>
      <span className="feed-time num">{clock(c.at)}</span>
      <div className="feed-body">
        <div className="feed-top">
          {c.to ? <Link to={c.to} className="feed-title">{c.title}</Link> : <span className="feed-title">{c.title}</span>}
          {c.status ? <StatusPill label={c.status.label} tone={c.status.tone} /> : <span className="cx-pill cx-pill-stone">{KINDS.find((k) => k.id === c.cat)?.label || "Event"}</span>}
          {c.count > 1 && <span className={`cx-pill cx-pill-${tone} num`}>×{fmt(c.count)}</span>}
        </div>
        {c.detail && <p className="feed-detail">{c.detail}</p>}
        <p className="row-meta">
          {c.count > 1 && c.first && c.first !== c.at ? <span className="num">first {clock(c.first)}</span> : null}
          {c.app && <button type="button" className="cx-link-btn num" onClick={() => open(appUrl(c.app))}>app {c.app}</button>}
          {c.link && <button type="button" className="cx-link-btn" onClick={() => open(c.link)}>Open link ↗</button>}
          {more.length > 0 && <button type="button" className="cx-link-btn" aria-expanded={openUp} onClick={() => setOpen(!openUp)}>{openUp ? "Hide updates" : `${more.length} more`}</button>}
        </p>
        {openUp && <ul className="feed-samples">{more.map((x, i) => <li key={i}>{x}</li>)}</ul>}
        {c.thing === "signal" && <div className="keys">{c.fresh && <k-key tone="quiet" thing="signal" record={c.id} move="seen">Mark seen</k-key>}<k-key tone="quiet" thing="signal" record={c.id} move="dismiss">Dismiss</k-key></div>}
      </div>
    </li>
  );
}

function FeedPage() {
  const all = useFeed();
  const [kind, setKind] = useState("");
  const shown = all.filter((c) => !kind || c.cat === kind);
  const days: { day: string; cards: Card[] }[] = [];
  for (const c of shown) {
    const d = dayOf(c.at);
    const last = days[days.length - 1];
    if (last && last.day === d) last.cards.push(c); else days.push({ day: d, cards: [c] });
  }
  return (
    <main className="cx-page">
      <div className="cx-header-row">
        <div>
          <h1 className="cx-title">Feed</h1>
          <p className="cx-sub">Chronological stream of platform activity and alerts, grouped by incident.</p>
        </div>
        <div className="cx-seg" role="tablist" aria-label="Event category">
          {KINDS.map((k) => {
            const n = k.id ? all.filter((c) => c.cat === k.id).length : all.length;
            return (
              <button key={k.id} type="button" role="tab" aria-selected={kind === k.id} className="cx-seg-btn" onClick={() => setKind(k.id)}>
                {k.label} <span className="cx-seg-count num">{n}</span>
              </button>
            );
          })}
        </div>
      </div>
      {days.length === 0 ? <section className="cx-panel"><p className="cx-muted-txt">No events match this filter yet.</p></section> : days.map((d) => (
        <section className="cx-panel feed-day" key={d.day}>
          <h2 className="feed-day-name">{d.day}</h2>
          <ul className="feed">{d.cards.map((c) => <FeedCard key={c.key} c={c} />)}</ul>
        </section>
      ))}
    </main>
  );
}

const TABS: { to: string; label: string; on: (p: string) => boolean }[] = [
  { to: "/", label: "Overview", on: (p) => p === "/" },
  { to: "/feed", label: "Feed", on: (p) => p.startsWith("/feed") },
  { to: "/alerts", label: "Alerts", on: (p) => p.startsWith("/alert") },
  { to: "/monitors", label: "Monitors", on: (p) => p.startsWith("/monitor") || p.startsWith("/composite") },
  { to: "/experiments", label: "Experiments", on: (p) => p.startsWith("/experiment") },
  { to: "/probe", label: "Probe", on: (p) => p.startsWith("/probe") },
];

function Top() {
  const { pathname } = useLocation();
  const openAlerts = useRecords("alert", { places: OPEN, limit: 50 });
  const invMap = useInvMap();
  const n = openAlerts.filter((a: any) => alertState(a, invMap.get(a.id)).bucket === "active").length;
  return (
    <header className="mast">
      <Link to="/" className="logo">Pulse</Link>
      <nav className="tabs" aria-label="Pulse">
        {TABS.map((t) => (
          <Link key={t.to} to={t.to} aria-current={t.on(pathname) ? "page" : undefined}>
            {t.label}{t.label === "Alerts" && n > 0 ? <span className="tab-count num">{n}</span> : null}
          </Link>
        ))}
      </nav>
    </header>
  );
}

function App() {
  return (
    <div className="app">
      <Top />
      <Routes>
        <Route path="/" element={<Overview />} />
        <Route path="/feed" element={<FeedPage />} />
        <Route path="/alerts" element={<AlertsPage view="active" />} />
        <Route path="/alerts/noise" element={<AlertsPage view="noise" />} />
        <Route path="/alerts/closed" element={<AlertsPage view="closed" />} />
        <Route path="/alert/:id" element={<AlertsPage view="active" />} />
        <Route path="/log" element={<Navigate to="/alerts/closed" replace />} />
        <Route path="/monitors" element={<MonitorsPage />} />
        <Route path="/monitor/:id" element={<MonitorDetail thing="monitor" />} />
        <Route path="/composite/:id" element={<MonitorDetail thing="composite" />} />
        <Route path="/experiments" element={<ExperimentsPage />} />
        <Route path="/experiment/:id" element={<ExperimentDetail />} />
        <Route path="/probe" element={<ProbePage />} />
        <Route path="*" element={<Navigate to="/" replace />} />
      </Routes>
    </div>
  );
}

start(<App />);

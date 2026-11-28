# Pulse — Full Export (`a1l5yfb10v8q`, `v36`)

- **Live Version:** `v36` (tag `pulse-v36`)
- **Live Commit:** `0434ff65ff3107fa698d87b51316a59252e5beab`
- **Live Interface:** `a1l5yfb10v8q.se4usgyw2hkmr`

Pulse is our production observability control plane built purely over raw **DEN** OTLP spans, logs, and metrics. It runs 22 live monitors (5-minute cadence; 1-minute `fast` pacing for critical monitors), **System 1** fast triage via **Jev**, **System 2** root-cause investigation via **Codex** in a Tensorlake sandbox over MCP, signed webhook **Signal** folding, and closed-loop **Experiments**.

Crucially, even if Pulse did not exist, **Seed itself could build Pulse** — as a standalone app or as new tabs on itself — and continuously evolve its `S0 -> S1 -> S2 -> Experiment` pipelines directly on top of DEN.

## Contents

- [`app.qnt`](./app.qnt) — Full Quint specification (6 verified record types: `Monitor`, `Composite`, `Alert`, `Investigation`, `Experiment`, `Signal`; 8 proved invariants; 1m/5m timers; sealed doors).
- [`modules/`](./modules) — All 6 Verus-proved Rust WASM modules:
  - [`den_door.rs`](./modules/den_door.rs) — System 0 SQL monitor & experiment runner against DEN.
  - [`triage_door.rs`](./modules/triage_door.rs) — System 1 fast triage via Jev.
  - [`s2_dispatch.rs`](./modules/s2_dispatch.rs) — System 2 dispatcher launching Codex in a Tensorlake `unikon-agent` sandbox.
  - [`page_door.rs`](./modules/page_door.rs) — Escalated Datadog event paging.
  - [`door_auth.rs`](./modules/door_auth.rs) — Constant-time HMAC-SHA256 webhook verification.
  - [`door_sign.rs`](./modules/door_sign.rs) — Kernel-boundary vault credential signer.
- [`ui/`](./ui) — Full live React UI (`a1l5yfb10v8q.se4usgyw2hkmr`).
- [`traces/live-den-trace.json`](./traces/live-den-trace.json) — Sanitized real production OTLP trace from `production_a1l5yfb10v8q.otel_spans`.

Runs natively on [`arni-labs/temper-v2`](https://github.com/arni-labs/temper-v2). Zero secrets included.

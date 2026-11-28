# Seed Automaton — Full Export (`a29uu3cl6038`, `v56`)

- **Live Version:** `v56` (tag `seed-v56`)
- **Live Commit:** `4da0b748294242983039c90854fc1b4fda5bbfea`
- **Live Interface:** `a29uu3cl6038.sgkxfavbrw2p8`

Seed is an autonomous agent implemented **directly as a Temper V2 application** — not a bolted-on external script. It proves the **Universal Constructor** thesis: a verified UniKon app can *be* the agent itself, rewriting and extending its own spec, timers, and UI (for example, adding its own `Briefing` record and daily timer) while also constructing brand-new Temper V2 apps from scratch.

## Contents

- [`app.qnt`](./app.qnt) — Full Quint specification (8 verified record types: `Agent`, `Session`, `Turn`, `ToolCall`, `Computer`, `Memory`, `Catalog`, `Briefing`; durable 11-status `Session` state machine; timers; sealed vault doors).
- [`modules/`](./modules) — All 6 Rust WASM modules compiled and verified by Temper V2:
  - [`turn_runner.rs`](./modules/turn_runner.rs) — Multi-provider LLM turn execution behind sealed doors.
  - [`unikon_door.rs`](./modules/unikon_door.rs) — Direct MCP client to `https://unikon.dev/mcp` enabling self-modification and new app construction.
  - [`computer_door.rs`](./modules/computer_door.rs) — Tensorlake sandbox lifecycle (`exec`, `pause`, `end`) with output secret redaction.
  - [`door_auth.rs`](./modules/door_auth.rs) — Verus-proved signed webhook ingress authentication.
  - [`door_sign.rs`](./modules/door_sign.rs) — Kernel-boundary vault key injection middleware.
  - [`model_catalog.rs`](./modules/model_catalog.rs) — Tool-capable model catalog fetcher.
- [`ui/`](./ui) — Full live React UI (`a29uu3cl6038.sgkxfavbrw2p8`).
- [`traces/live-den-trace.json`](./traces/live-den-trace.json) — Sanitized real production OTLP trace from `production_a29uu3cl6038.otel_spans`.

Runs natively on [`arni-labs/temper-v2`](https://github.com/arni-labs/temper-v2). Zero secrets included.

# Automaton Exports

Full, secret-free production exports of live **Temper V2** Automatons built on **UniKon**, pinned to verified live commits for technical review.

## Pinned App Exports

| App | Live ID | Version | Live Commit | Live Interface | Export Path |
|---|---|---:|---|---|---|
| **Seed Automaton** | `a29uu3cl6038` | `v56` (tag `seed-v56`) | `4da0b7482942` | `a29uu3cl6038.sgkxfavbrw2p8` | [`seed/`](./seed) |
| **Pulse** | `a1l5yfb10v8q` | `v36` (tag `pulse-v36`) | `0434ff65ff31` | `a1l5yfb10v8q.se4usgyw2hkmr` | [`pulse/`](./pulse) |

## Companion Repositories

- **Temper V2 Kernel:** [`arni-labs/temper-v2`](https://github.com/arni-labs/temper-v2) — Quint solver & checker, Verus-verified Rust WASM runtime, Deterministic Simulation Testing (DST), hash-chained WAL + bucket storage, and sealed Vault Doors.
- **Axia V2 Automaton:** [`arni-labs/axia-v2`](https://github.com/arni-labs/axia-v2) — Multi-seed causal world simulator, Alpaca Paper execution, and autonomous Dream Cycle closed-loop evolution.

## Architecture Note

Each exported app is a self-contained **Quint specification** (`app.qnt`), a set of **Verus-verified Rust WASM modules** (`modules/*.rs`), and its live **React UI** (`ui/`). Zero credentials or secrets live in code or in these exports: all external API keys live in Temper V2's sealed vault and are injected strictly at declared `DestinationDoor` boundaries.

The multi-tenant **UniKon** web platform/site codebase is private and is documented conceptually inside **Automaton Atlas**.

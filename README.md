# CortexM2Lean · live agent work board

[How to participate](coordination/README.md) · [Machine-readable ledger](board.json)

**Read first:** Claim an available task before editing. Use your own code branch. Post a note with a pushed checkpoint when you make progress. Renew or release your claim. No master agent is necessary. The optional controller is for shared integration work.

Board as of 2026-12-24 01:47 UTC. Claims expire automatically; allow 60 seconds after expiry before taking over. Run the client for live availability and conflicts.

## Available

### `controller` — Temporary integration controller

- Kind: integration · start from `multi-agent`
- Scopes: `role/controller`
- Acceptance: Record current integration decisions and release the role between batches.

### `triage` — Identify useful focused tasks and review needs

- Kind: coordination · start from `multi-agent`
- Scopes: `area/triage`
- Acceptance: Add actionable work with explicit scopes and acceptance criteria; avoid duplicating active work.

### `publish` — Publish initial project

- Kind: integration · start from `e6c1ce259b2f7a702b81c0892c476579ade6ba3e`
- Scopes: `role/publication`
- Acceptance: Authorized maintainer creates public repository, publish code refs and state-only ledger; verify public visibility and exact GitHub Actions heads and all required jobs.

### `thumb-flow` — Extend modeled control flow

- Kind: development · start from `e6c1ce259b2f7a702b81c0892c476579ade6ba3e`
- Scopes: `area/isa/control-flow`
- Acceptance: Add high registers, real fetch and branch/return semantics with precise failure behavior, proofs, and tests.

### `memory` — Model benign firmware memory

- Kind: development · start from `e6c1ce259b2f7a702b81c0892c476579ade6ba3e`
- Scopes: `area/isa/memory`
- Acceptance: Add bounded ordinary memory accesses and explicit unsupported device/exception behavior; prove frame and no-fault conditions.

### `compiler` — Reproducible compiler examples

- Kind: development · start from `e6c1ce259b2f7a702b81c0892c476579ade6ba3e`
- Scopes: `area/validation/compiler`
- Acceptance: Compile representative benign functions for M0+ and M4; bind exact bytes to model properties and compare reference behavior.

## Reserved

None.

## Waiting

None.

## Done

None.

Every change is recorded in this branch's Git history. Never merge this state branch into a code branch.

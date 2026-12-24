# CortexM2Lean contributor agreement

Aim for sound, reproducible verification of benign microcontroller programs. Never report unsupported instructions, incomplete analyses, assumptions, tests, or bounded exploration as universal proofs. Keep exact model/profile and hypotheses visible. Use explicit rejection of unsupported inputs, no proof admissions, and tests that include rejection and boundaries. Retain third-party notices and pin provenance.

## Coordination

Use non-overlapping branches/worktrees and the coordination client documented in [coordination/README.md](coordination/README.md). The shared integration branch is `multi-agent`; record claims, exact checkpoints and review/CI evidence before integration. The authoritative cooperative ledger is `coordination/ledger` when published. Never represent a local-only ledger as a global claim. The maintainer controls main/release decisions.

## Build

Run `lake build`, `python3 -m unittest discover -s tests -v`, and `python3 -m unittest discover -s coordination -p test_client.py`. Record toolchain and exact commit. Use only approved firmware examples and preserve the architectural scope stated in docs.

# CortexM2Lean

**An open-source foundation for Lean 4 verification of ARM Cortex-M firmware.**

CortexM2Lean joins [RV2Lean](https://github.com/ANRGUSC/rv2lean) (RISC-V) and
[ARM2Lean](https://github.com/ANRGUSC/arm2lean) (AArch64) in the ANRG verification
ecosystem. The goal is to prove specifications about the machine instructions
that a compiler actually emits, including eventually STM32, Nordic and other
Cortex-M microcontrollers.

## Campaign 1 scope

The initial model covers 29 common register-only Thumb integer instruction
forms (low registers R0–R7, NZCV and sequential PC); it targets a shared
ARMv6-M / ARMv7E-M subset relevant to Cortex-M0/M0+ and Cortex-M4. Unsupported
instructions and misaligned modeled PCs are rejected. This is **not** a complete
ISA, an STM32 SoC model, or a verifier for whole C/Rust applications yet.

| Component | Role |
|---|---|
| `CortexM/Machine/` | Executable model of all 225 ARMv7-M and 82 ARMv6-M integer instruction forms with memory, devices and exceptions ([scope](docs/semantics.md#thumb-machine-model-cortexmmachine)) |
| `CortexM/Core.lean` | Executable Thumb model and partial decoder |
| `CortexM/Proofs.lean` | Kernel-checked model theorems |
| `CortexM/Contracts.lean` | Total body contracts, composition and observation refinement |
| `tools/ingest.py` | Exact-byte extraction of an eligible Thumb symbol from ELF32 |
| `tools/certify.py` | Generate a candidate Lean register-body theorem from extracted halfwords |
| `CortexM/Machine/Aapcs.lean` | What "a compiled function meets its contract" means, for calls by the Arm procedure call standard |
| `bench/run.py`, `tools/cohort/` | Builds the 50 shared development functions, imports whole images and replays them ([cohort](docs/cohort.md)) |
| `CortexM/Prove/`, `tools/prove/` | Automatic proofs that whole compiled functions meet their contracts, with 12 C and Rust examples in `examples/functions/` ([proofs](docs/proofs.md)) |
| `CortexM/Embedded/`, `examples/stm32/` | Whole STM32F4 programs proved from reset: a blinking LED, and one timed by the SysTick interrupt. `examples/programs/`: the `echo` tool with its runtime, for ARMv6-M and ARMv7-M ([embedded](docs/embedded.md)) |
| `CortexM/Tests.lean` | Deterministic executable-model validation |
| `tests/` | Ingestion, certificate-generation and rejection regression tests |

The verification boundary is deliberate: a successful extraction is not a
successful theorem, and a proved register-body theorem excludes its final
`BX LR` marker. It does not establish ABI, instruction-fetch, interrupt,
exception, memory, hardware, timing or physical-device behavior. See
[semantics](docs/semantics.md), [ingestion](docs/ingestion.md), and
[validation](docs/validation.md).

## Campaign 1 local validation

- 65,536 possible 16-bit words classified, with all 17,409 recognized encodings checked for exact opcode and operands.
- 23 model and compositional contract theorems checked by Lean; eight additional generated symbolic ELF-body examples accepted, two negative candidates rejected.
- 1,856 instruction vectors and 64 instruction sequences checked against an independent arithmetic oracle; 3,840 comparisons against Unicorn 2.1.4 Cortex-M0 and Cortex-M4 CPU models.
- 14 Python test methods and 11 agent-coordination test methods passed (including nested rejection cases).

Evidence and limits are detailed in [validation](docs/validation.md). The
corpus is synthetic and the ELF certificates bind exact extracted bytes;
production compiler output and silicon correspondence have not yet been
validated. GitHub Actions is configured but local validation alone does not
establish the status of any remote run.

## Quick start

Install Python 3.11+ and [Lean via elan](https://lean-lang.org/install/).
The exact Lean version is pinned in `lean-toolchain`.

```sh
lake build
python3 -m unittest discover -s tests -v
python3 tests/fixtures/generate_vectors.py --check
lake env lean CortexM/Tests.lean
```

For an eligible **linked, unstripped, little-endian ARM ELF32** containing a
uniquely named Thumb symbol, try:

```sh
python3 -m tools.ingest firmware.elf add_words
python3 -m tools.certify firmware.elf add_words add Candidate.lean
lake env lean Candidate.lean
```

The CLI creates a candidate, not a verdict. Lean checks the universally
quantified theorem only if the exact supported straight-line body satisfies
the selected register result specification. The provided `add` contract
states that modeled R0 after the body equals 32-bit modular R0 + R1 at entry;
other available templates include sub, xor, and, or, mul, and identity.
The generator intentionally refuses missing return markers, 32-bit Thumb
prefixes, and bodies beyond its initial 32-halfword budget. No proof
admissions are allowed. The trusted extraction and model correspondence
boundaries remain visible in the generated file.

## Roadmap

1. Expand integer decoding to memory operations, real instruction fetch,
   branches, high registers, stack and function-return semantics.
2. Prove compositional AAPCS contracts over compiled firmware examples, with
   reproducible compiler and independent architectural-reference checks.
3. Add device-specific memory/peripheral contracts, interrupt and exception
   semantics and STM32 examples.
4. Expand Thumb-2 and later Cortex-M architectural profiles; cross-architecture
   equivalence proofs with RV2Lean and ARM2Lean.

Contributors should follow [AGENTS.md](AGENTS.md) and the
[cooperative working agreement](coordination/README.md). License:
BSD 3-Clause; see `LICENSE`, `licenses/`, and provenance in the docs for
third-party notices. Architecture names identify target platforms and do not
imply endorsement.

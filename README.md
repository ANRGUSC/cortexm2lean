# CortexM2Lean

**Lean 4 proofs about the machine code of ARM Cortex-M firmware.**

You compile C or Rust as usual. CortexM2Lean reads the linked ELF, turns the bytes that run into a Lean value, and proves
statements about them with Lean's kernel. The compiler doesn't have to be trusted, because the proof is about its output.
It is for people who write firmware and want more than tests for a function, and for people who do research on such proofs.

It is a research tool. It covers ARMv6-M (Cortex-M0, M0+) and ARMv7-M (Cortex-M3, and M4 without DSP and floating point).

## Quick start

<!-- commands -->
```sh
sudo apt-get update && sudo apt-get install -y elan python3-venv  # other systems: https://lean-lang.org/install/
python3 -m venv .venv && . .venv/bin/activate
pip install git+https://github.com/ANRGUSC/cortexm2lean
cortexm2lean setup                             # builds the Lean library, about half a minute
cortexm2lean example demo
cortexm2lean prove --elf demo/clamp_u32.elf --profile armv7m --signature demo/clamp_u32.json \
  --contract demo/clamp_u32.lean --name clamp_u32.contract --out demo/proof
```

The last line prints `"label": "unconditional"`: for every input that the contract allows, the compiled function returns without a fault with the
right result, and changes no other memory. More in [install and use](docs/install.md).

## What is proved

- **Whole functions, automatically.** One command, no hand-written proof. It works on short functions of C and Rust, and fails on many longer ones.
- **Whole programs, from reset.** Three programs, with proofs written by an AI agent for each one and checked by Lean: a blinking LED on an STM32F429, the same
  timed by the SysTick interrupt, and the `echo` tool with its C runtime ([details](docs/embedded.md)).

<!-- results -->
|  | ARMv6-M | ARMv7-M |
| --- | --- | --- |
| Instruction forms modelled and tested | 82/82 (100.0%) | 225/225 (100.0%) |
| Functions imported from their ELF | 50/50 (100.0%) | 50/50 (100.0%) |
| Functions that agree with an emulator on 200 inputs each | 50/50 (100.0%) | 50/50 (100.0%) |
| Functions proved automatically | 18/50 (36.0%) | 22/50 (44.0%) |
| Programs proved from reset, with an agent-written proof | 2/5 (40.0%) | 3/5 (60.0%) |

Some of the unproved functions had less time than the scorecard allows, so this row can still rise ([details](docs/scorecard.md)).
<!-- end of results -->

[Scorecard](docs/scorecard.md) with labels, causes of the failures, and how to reproduce each number. These are development results: the tool was
built while looking at these functions. The held-out half has not been run yet.

## What you still have to trust

- Lean's kernel with its three standard axioms. No `sorry`, no `native_decide`, no `bv_decide` in these proofs.
- The [instruction model](docs/semantics.md). It agrees with two emulators (Unicorn and qemu) on all test vectors, but was not compared with silicon.
- That your contract says what you mean, and that some input meets its precondition. The tool doesn't check that, and a contract without any allowed input is proved trivially.
- The assumptions of every function proof: 8192 bytes of free stack, ordinary RAM, no interrupt that changes the function's memory, processor settings as after reset
  ([list](docs/cohort.md#the-call-contract)).

Not covered: time and cycles, DSP, floating point, Armv8-M, DMA, more than one core, and what a peripheral does with a write.

## Documentation

| Page | Content |
|---|---|
| [Install and use](docs/install.md) | the command, and the library in your own Lake project |
| [Scorecard](docs/scorecard.md) | results on the shared development set, limits |
| [Function proofs](docs/proofs.md) | how the automatic prover works |
| [Calls and imports](docs/cohort.md) | what "meets its contract" means, how an ELF is imported |
| [Whole programs](docs/embedded.md) | the programs proved from reset, interrupts |
| [Instruction model](docs/semantics.md) | scope, choices, validation |
| [Changes](CHANGELOG.md) | versions |

The first version of the project, a small register-only model with its own extraction tools, is still here (`CortexM/Core.lean`,
`tools/ingest.py`, `tools/certify.py`, [ingestion](docs/ingestion.md), [validation](docs/validation.md)). New work doesn't use it, and its generated proofs use `bv_decide`.

## Development

```sh
lake build && lake build CortexM.Prove         # model and programs, then the prover
pip install -e '.[replay]'                     # adds the Unicorn emulator
python3 -m unittest discover -s tests
```

Contributors follow [AGENTS.md](AGENTS.md). Sister projects: [RV2Lean](https://github.com/ANRGUSC/rv2lean) (RISC-V) and
[ARM2Lean](https://github.com/ANRGUSC/arm2lean) (AArch64). License: BSD 3-Clause, see `LICENSE` and `licenses/` for third-party notices.
Architecture names identify target platforms and do not imply endorsement.

# Scorecard, development half

*Made by `bench/scorecard.py` from the files in `evidence/`. Don't edit it by hand.*

Six measures of the CC2Lean scorecard, version 1.1, on the 50 shared development functions and 5 development programs. The two profiles are separate rows, and nothing is averaged. **Held-out half: not run yet.**

Version 1.1 was adopted on 2026-12-31, after development results were known. It changes one thing: functions proved from the start data of their image are a class of their own, `start-data`, shown beside measure 4 and never added to it.

| Profile | 1 Instruction semantics | 1, modelled only | 2 Exact-byte import | 3 Reference agreement | 4 Checked properties | 5 Complete guarantees, automatic | 5, assisted | 6 Proof admission |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| **ARMv6-M** | 82/82 (100.0%) | 0 | 50/50 (100.0%) | 50/50 (100.0%) | 23/50 (46.0%) | 0/5 (0.0%) | 2/5 (40.0%) | 4600/10000 (46.0%) |
| **ARMv7-M** | 225/225 (100.0%) | 0 | 50/50 (100.0%) | 50/50 (100.0%) | 28/50 (56.0%) | 0/5 (0.0%) | 3/5 (60.0%) | 5600/10000 (56.0%) |

- **ARMv6-M, memory:** 3 functions used more than the limit of 6 GB, which Lean's own setting doesn't enforce strictly. 0 of them count as proved.
- **ARMv7-M, memory:** 2 functions used more than the limit of 6 GB, which Lean's own setting doesn't enforce strictly. 0 of them count as proved.
- **Modelled only** counts forms in the model with fewer than 64 agreeing vectors.
- **Assisted** means that an agent wrote the proof for this program. Lean checks it like any other.

## Labels of measure 4

| Profile | unconditional | start-data | restricted | conditional | contradicted | unsupported | inconclusive |
| --- | --- | --- | --- | --- | --- | --- | --- |
| ARMv6-M | 23 | 0 | 0 | 0 | 2 | 0 | 25 |
| ARMv7-M | 28 | 0 | 0 | 0 | 2 | 0 | 20 |

Contradicted means that Lean checked a proof that the code breaks its contract on some input, because the original code disagrees with its own documentation. The input can be given by hand (`evidence/proofs-dev.json` says which). Unconditional proofs hold for any values of writable globals. Start-data means that the theorem has exactly one premise, the same for every function: every writable section of the ELF, whole, holds its start values at the call. It says nothing about other states, and nothing checks that a caller is in such a state. The judge gives this label to that one statement only. The same claim with another list, or behind hypotheses, is conditional and is not counted. A theorem of any other form is refused.

The 5 minutes cover proof, witness and search for a counterexample. After that, a separate process checks each finished theorem once more. On ARMv6-M this took at most 61.4 seconds. On ARMv7-M this took at most 40.2 seconds.

Causes of the unsupported and inconclusive rows:

| Cause | ARMv6-M | ARMv7-M |
| --- | --- | --- |
| contract goal not solved | 7 | 6 |
| memory limit | 5 | 4 |
| memory bound not proved | 4 | 2 |
| time limit | 4 | 2 |
| load from a table at an unknown index | 3 | 2 |
| region content not solved | 2 | 2 |
| access that could not be placed | 0 | 1 |
| no rule for an instruction | 0 | 1 |

## Programs of measure 5

| Program | ARMv6-M | ARMv7-M |
| --- | --- | --- |
| PD1 | unconditional, assisted | unconditional, assisted |
| PD2 | inconclusive (no proof) | inconclusive (no proof) |
| PD3 | inconclusive (no proof) | inconclusive (no proof) |
| CD1 | unconditional, assisted | unconditional, assisted |
| CD2 | unsupported (the frozen image is ARMv7-M code) | unconditional, assisted |

PD1 is `echo` from sbase, CD1 a blinking LED and CD2 the same timed by SysTick ([details](embedded.md)). For `echo` the frozen contract covers up to 7 arguments of at most 256 bytes in all.

## Reproduce

| Measure | Command | Evidence |
| --- | --- | --- |
| 1 | `lake build thumb && python3 tests/machine/coverage.py .lake/build/bin/thumb` | `evidence/instruction-coverage.json` |
| 2 and 3 | `python3 bench/run.py` | `evidence/cohort-dev.json` |
| 4 and 6 | `python3 bench/prove.py`, after `bench/run.py` | `evidence/proofs-dev.json` |
| 5 | `lake build Stm32 Programs && lake env lean tests/embedded/Axioms.lean`, then `tools/embedded/frozen.sh` for the frozen contracts | `evidence/programs-dev.json` |
| this page | `python3 bench/scorecard.py` | `evidence/scorecard-dev.json`, one line per function |

Measures 2, 3, 4 and 6 need the frozen cohort, which is not in this repository ([setup](cohort.md#reproduce)).

## Covered, assumed, unsupported

| Part | Status | What that means |
| --- | --- | --- |
| Compiler | covered | Proofs are about the bytes of the linked ELF, bound by SHA-256. The compiler, the linker and the runtime helpers they add need not be trusted. |
| Calling convention (ABI) | covered | Arguments and results by the Arm procedure call standard, r4 to r11 and SP restored. Structs passed by value can't be stated. |
| Stack | assumed | 8192 bytes are free below SP at the call. |
| Runtime and host | covered | The C runtime inside the program images is proved with them. For `echo`, the host puts the arguments into RAM before reset. |
| Memory | covered | Every access is checked. Memory outside the writable ranges and the call's stack is unchanged. A read-only region may be written if it is restored before the return. |
| Memory layout | assumed | Regions and stack are ordinary RAM at addresses that don't overlap, and none is at address 0. That includes empty regions. |
| Processor settings | assumed | As after reset: division by zero gives 0, and ARMv7-M allows unaligned word access. |
| Interrupts | covered | In the SysTick program, at every instruction boundary at least 29 instructions after the last one. |
| Interrupts during a function call | assumed | None changes the call's memory. |
| Peripherals | assumed | A read can return any value and a write is recorded. A write has no other effect in the model. |
| Instruction set | covered | All integer forms of both profiles (measure 1). The model was compared with two emulators, not with silicon. |
| DSP, floating point, coprocessor, Armv8-M | unsupported | Refused. |
| Several cores, DMA | unsupported | Not modelled. |
| Time and cycles | unsupported | Not modelled. The interrupt gaps count instructions. |

Trusted in every row: Lean's kernel with the axioms `propext`, `Classical.choice` and `Quot.sound`, the statement of the contract, the instruction model, and the reading of the ELF, which a second reader without shared code checks byte by byte.

## Limits

- Development results only. The tool was built while looking at these functions, so the held-out half can come out lower.
- Measure 3 is a test on 200 inputs for each function, not a proof.
- The contracts follow the documentation of the original code. An agent wrote them and another one reviewed them.

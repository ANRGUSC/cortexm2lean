# Campaign 1: register-only Thumb semantics

## Scope

The model targets a common unpredicated ARMv6-M / ARMv7E-M subset
(Cortex-M0/M0+ and Cortex-M4) with 32-bit low general registers R0–R7,
APSR N/Z/C/V, and a modeled next-instruction address (PC). It handles 29
instruction forms, including aliases, and exactly 17,409 distinct 16-bit
halfwords: 0x0000–0x43ff and the exact NOP 0xbf00.

The architecture references are the [Cortex-M0+ instruction set summary](https://support.arm.com/documentation/ddi0484/c/Programmers-Model/Instruction-set-summary)
and [Cortex-M0+ Devices Generic User Guide](https://documentation-service.arm.com/static/5f04aadfdbdee951c1cdc957)
(instruction descriptions in chapter 3). The Cortex-M4 target is restricted
to the common unpredicated subset. The Lean model is an independently
implemented subset, not an official Arm semantics.

| Instruction group | Accepted forms | NZCV effects |
|---|---|---|
| No operation | NOP (exact encoding) | All preserved |
| Move | MOVS low-to-low (LSLS #0 alias), MOVS #imm8 | NZ set; CV preserved |
| Addition/subtraction | ADDS/SUBS register, imm3, imm8; RSBS #0 | NZCV set |
| Carry arithmetic | ADCS, SBCS | NZCV set, incoming C used |
| Comparison | CMP register/imm8, CMN register | NZCV set, registers unchanged |
| Logical | ANDS, EORS, ORRS, BICS, MVNS, TST | NZ set; CV preserved; TST does not write a register |
| Shift and rotate | LSLS, LSRS, ASRS immediate/register; RORS register | NZC set; V preserved |
| Multiply | MULS, low 32-bit result | NZ set; CV preserved |

Arithmetic wraps modulo 2^32. On subtraction, carry means no borrow.
SBCS adds the one's complement of the source and incoming carry. Signed
overflow is distinct from unsigned carry. Immediate LSR/ASR use an encoded
zero to represent shift by 32. Register-based shifts and rotates use the low
eight bits of the shift-count register. A register count of zero leaves carry
unchanged; shifts by 32 and larger are handled explicitly. ROR by a nonzero
multiple of 32 leaves the value unchanged and sets carry to its top bit.

## Trust boundaries and limitations

- Instruction halfwords are supplied by the caller in semantic order;
  the model does not fetch from memory or prove that this order is the
  execution path of a linked ELF.
- PC is the instruction address, **not** the architectural PC value used
  as an operand. No modeled instruction reads PC as an operand. PC is
  checked for halfword alignment and increments by two modulo 2^32. An
  address wraparound represents model arithmetic, not proof of valid
  mapped instruction memory.
- Assume Thumb execution, outside an IT block, no asynchronous events or
  exceptions/faults, and no memory or peripheral interactions. No high
  registers, SP, LR, other status fields, privilege, timer, interrupt,
  branch, stack, exception, MMIO, 32-bit instruction, or cycle model is
  provided.
- `decode` rejects all other halfwords, including 32-bit prefixes and IT.
  `stepWord` rejects a misaligned instruction address. `runWords` stops
  at the first rejection and returns `none`. It treats an empty sequence
  as an identity, not as a successful MCU routine return.
- Theorems quantify over the Lean model and supplied words. They do not
  certify the complete ARM architecture, STM32 device behavior, compiler
  correctness, fault freedom of real execution, or fetch/byte provenance.

## Proofs

`CortexM/Proofs.lean` contains kernel-checked results:

- Register write same/other and instruction-level frame lemmas.
- Soundness of a successful decoded step, rejection of unsupported words,
  exact PC progress and alignment preservation.
- Sequence composition, totality of accepted sequences at aligned model PC,
  exact length-modulo-PC progression, and all-words-decoded and frame
  properties for successful sequences.
- A raw-word, two-instruction add-and-scale example over every 32-bit
  input, plus CMP and MOVS frame/flag properties and concrete arithmetic
  flag boundary proofs.

There are no admitted proofs or additional axioms. The proof of alignment
uses natural-number modular arithmetic rather than native proof shortcuts.
The proof-only results and independent concrete differential tests target
different sources of error: Lean checked the stated model properties,
whereas the validation workstream compares model behavior against reference
cases and emulator outputs. Neither establishes complete ARM semantics.

## Reuse and provenance

The low-register model uses the existing Lean 4 bitvector approach in
[ANRGUSC/arm2lean](https://github.com/ANRGUSC/arm2lean), adapting its state
and decoder structure and reusing the Flags and arithFlags definitions.
The files were obtained via the GitHub connector. The reviewed main ref
was `cb63519a961e3803688f5d6a5a04f45f884ab6f1`:

- [Arm2Lean/Model.lean](https://github.com/ANRGUSC/arm2lean/blob/cb63519a961e3803688f5d6a5a04f45f884ab6f1/Arm2Lean/Model.lean)
  (blob `66fba919bac96cf783c82b7c7def44713bed7163`): Flags definition,
  register extraction and update pattern.
- [Arm2Lean/Exec.lean](https://github.com/ANRGUSC/arm2lean/blob/cb63519a961e3803688f5d6a5a04f45f884ab6f1/Arm2Lean/Exec.lean)
  (blob `f3a9be3c568c2a9ab9991d7a09753162dbc36229`): arithFlags definition.

ARM2Lean license (blob `7214d592fcadfead972be16b7d152da90a0091d8`):

```text
BSD 3-Clause License

Copyright (c) 2026, Bhaskar Krishnamachari
All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this
   list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.

3. Neither the name of the copyright holder nor the names of its
   contributors may be used to endorse or promote products derived from
   this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```

# Thumb machine model (`CortexM/Machine`)

The full model, separate from the register-only one above. It covers every form of the two lists
in `tests/machine/profiles`: 82 for ARMv6-M and 225 for ARMv7-M (no DSP, no floating point).
`Config.profile` selects the list, and ARMv6-M rejects what it lacks.

| File | Content |
|---|---|
| `State.lean` | Registers, flags, system registers, memory, region map, checked loads and stores, read-over-write and frame lemmas |
| `Decode.lean` | `Instr` and `decode` |
| `Exec.lean` | `exec` for one instruction, IT blocks, exception entry and return, `step`, `run` |
| `Lemmas.lean` | `step_at` (a step at a ROM address without fetch or decoding), conditions after CMP, composition of runs |
| `Runner.lean`, `ThumbMain.lean` | Fast execution and test driver, about 1.8 s per million instructions. Not used by proofs |

## Outcomes
`step` gives a next state, a `fault` with its kind, `unsupported` with the words, or a `host` call
(SVC or BKPT, with the state after it). The caller serves a host call, or applies
`enterException cfg 11` for the architectural SVC. `run` stops at a given PC.

## Memory
- Flash is in `Config.rom`, RAM in `State.mem`. A store cannot change flash, so code never depends on the state.
- An access must lie in one region that permits it. Anything else is a fault, also an access that crosses from one region into the next.
- A device read takes the next value of the oracle `State.dev` and is counted. A device write is appended to `State.trace`. A word written to 0xE000ED08 also moves the vector table. No other device register has an effect, which includes the SysTick and NVIC registers and SCB_AIRCR.
- Unaligned LDR, STR, LDRH and STRH work on ARMv7-M in ROM and RAM, and fault on ARMv6-M, in device regions and with `unalignTrap`. LDM, STM, LDRD, STRD and exclusives always need alignment.

## Exceptions
`takeException n` can be applied at any instruction boundary. It checks PRIMASK, BASEPRI, FAULTMASK and
the priorities in `Config.prio`, which are group priorities and stay fixed during a run. Entry pushes the
8-word frame with 8-byte alignment. Return accepts 0xFFFFFFF1, 0xFFFFFFF9 and 0xFFFFFFFD and checks
the frame. Not modelled: tail-chaining, late arrival, lazy stacking, an interrupted LDM or STM, the entry of fault
handlers (a fault ends the run), and NONBASETHRDENA.

- **SVC:** `enterException cfg 11` ignores priorities. On hardware an SVC that can't be taken at the current priority becomes a HardFault. That is not modelled.
- **Nested return:** the model checks the stacked IPSR when it returns to a handler, and faults if it doesn't fit. This may be stricter than the architecture
  manual. It can only turn a run into a fault, so no proof of correct behaviour gains from it.

## Rejected
- Encodings: UNDEFINED, UNPREDICTABLE, reserved hints, other groups (DSP, coprocessor, PLDW). Also a 16-bit STM whose written-back base is in the list but not lowest, because it stores an UNKNOWN value.
- States: a branch in an IT block that is not last, IT, CBZ or CPS in an IT block, a load of the PC from an address that is not a multiple of 4, LDRD (literal) at such an address, STREX to another address or size than the open LDREX.

## Choices
- UDF in an IT block whose condition fails is a NOP, like any other instruction there.
- Hints and barriers do nothing. WFI and WFE finish at once.
- SP keeps bits 1:0 clear. 16-bit stack adjustments, PUSH and POP rely on SP being aligned in the start state.
- R0-R3 and R12 keep their values at exception entry. The architecture leaves them UNKNOWN.
- A plain store leaves the exclusive monitor open. Unprivileged code sees the same memory as privileged code.
- ARMv6-M is taken without its Unprivileged Extension. BASEPRI has 8 bits unless `prioMask` says otherwise.
- MSR can clear FAULTMASK at any priority, as in qemu.
- No timing.

## Validation
`tests/machine/coverage.py` makes the vectors with a fixed seed, replays them in Lean and compares the counts
with `evidence/instruction-coverage.json`.

- **Forms:** 307 pairs of form and profile, each with at least 64 vectors: 25,216 in all, and 128 for exception return. 0 disagreements.
- **Unicorn 2.1.4** serves the forms outside IT blocks, with accesses at and over the ends of RAM and stores to flash.
- **qemu-system-arm 8.2** serves IT blocks, system instructions, exclusives, unaligned faults, SVC entry and exception return.
- **Decoder:** all 65,536 halfwords per profile and about 450,000 words. The model accepts a word exactly if a form owns it and it has a defined meaning, by a second set of rules written in Python from the same knowledge of the manuals.

Limits:
- The immediates of UDF and BKPT come from the generator, because no emulator reports them.
- ARMv6-M MSR is compared without the Q flag, which qemu keeps and the architecture lacks.
- An unaligned STREX without an open monitor faults in the model but not in qemu, so it is not compared.
- WFI is compared only with a pending interrupt.
- Unicorn does not clear SP bits 1:0, so results where that matters are not taken from it.
- External interrupts, nested exceptions and devices have only the kernel-checked examples in `CortexM/Machine/Tests.lean`. Neither emulator is silicon.

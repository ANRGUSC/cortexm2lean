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

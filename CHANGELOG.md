# Changes

The version number is set in `lakefile.toml` only.

## 0.2.0, not released yet

New:

- **Instruction model** (`CortexM/Machine`): all 82 integer forms of ARMv6-M and all 225 of ARMv7-M, with memory, device regions, IT blocks, exceptions and interrupts.
  Each form was compared with Unicorn or qemu on at least 64 vectors.
- **Import of linked ELFs** (`tools/cohort`): follows the code from the entry point through calls, jump tables and literal pools, and binds the result to the hash of the file.
  A second reader compares the bytes.
- **Call contracts** (`CortexM/Machine/Aapcs.lean`): what it means that a compiled function meets its contract.
- **Automatic proofs of whole functions** (`CortexM/Prove`, `tools/prove`): with standard axioms only. If the code is wrong, the tool can prove that instead.
  A separate process, `checkproof`, judges each finished theorem. Functions with writable globals are proved for any start values of them.
- **Whole programs proved from reset** (`CortexM/Embedded`, `examples`): blinking LED, the same with the SysTick interrupt, and `echo`.
- **Package**: the `cortexm2lean` command, and the Lean library as a Lake dependency.
- **[Scorecard](docs/scorecard.md)** made from the evidence files.

Known limits:

- Many functions are still out of reach of the automatic proofs. The scorecard gives the counts and causes.
- Loops are unrolled, so a loop whose end depends on a long input reaches the time limit.
- Proofs of whole programs are written for each program.
- No DSP, no floating point, no Armv8-M, no timing. Structs passed by value can't be stated in a signature.

What a proof rests on: Lean's kernel with `propext`, `Classical.choice` and `Quot.sound`, the instruction model, the contract, the reading of the ELF, and the
[assumptions of a call](docs/cohort.md#the-call-contract).

## 0.1.0

The first model: 29 register-only instruction forms, extraction of one function's bytes, and generated proofs of straight-line code.

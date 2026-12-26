# Whole board programs, from reset

Two programs for an STM32F429 are proved about their final ELF files: [blinky](../examples/stm32/blinky) (an LED blinks
for ever) and [systick](../examples/stm32/systick) (the same, timed by the SysTick interrupt). Both are unchanged C from the
[bare-metal programming guide](https://github.com/cpq/bare-metal-programming-guide) (MIT), built with clang 18.

## What is proved

- `Blinky.blinky`: from reset, for every `k`, the machine reaches a state whose peripheral writes are exactly the first `k`
  of an endless sequence. Any number of instructions can run without a fault, and the writes are always a beginning of it.
- `Systick.systick`: from reset the program turns SysTick on. Then, for every list of gaps of at least 29 instructions
  (up to 4,000,000,000 exceptions), the run with one exception after each gap exists, does exactly the listed writes and
  exception entries in this order, and the tick counter equals the number of exceptions. A gap can end at any
  instruction boundary, also inside an IT block. `IRun.det` says that the run is the only one.

Both hold for all SRAM contents, registers and flags before reset, all values that peripherals return, and all contents of
flash outside the image. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## `echo`, a program with functions and strings

`EchoV6m.echo_v6m` and `EchoV7m.echo_v7m` are about the `echo` tool of [sbase](https://github.com/michaelforney/sbase) (MIT)
with a small C runtime, one image for each profile ([files](../examples/programs/echo)). A host puts the arguments into a
mailbox in RAM before reset. For up to 7 arguments that take at most 256 bytes together with the program's name and the zeros,
the program runs from reset without a fault to a branch to itself. Then `done` is set, the status is 0, standard output is `echo args` (the
arguments with single spaces, and a newline unless the first one is `-n`), and standard error is empty. The rest of RAM, registers, flags and
flash are arbitrary. The board is qemu's mps2-an385: flash at 0, RAM at 0x20000000, no interrupts.

Every function has its own contract (`strlen`, `strcmp`, `host_write`, `fputc`, `fputs`, `putword`, `fshut`, `main` and so on),
with the memory ranges it can change. Callers use only that contract. `examples/programs/echo/Spec.lean` is shared by both images.

## The parts, in `CortexM/Embedded`

| File | Content |
|---|---|
| `Run.lean` | `Path` (exact number of instructions), `Within` (block contract with a time bound), rules for sequence, counting loop and endless loop, and `step_trace`: an instruction only appends to the trace |
| `Stm32.lean` | memory map, `Holds` (flash has the image), `reset` |
| `Interrupt.lean` | `IRun` (run of a schedule), `handled` (handler rule), `irun_of_contracts` (system rule) |
| `Tactic.lean` | `istep`: symbolic execution of one instruction |
| `Host.lean`, `HostTactic.lean` | the plain board, `Reach` (total correctness without a time bound), `Frame` (changed memory ranges), `Returned` (what a function keeps for its caller), `hstep` |

The handler rule takes the contract of the handler's code and gives the effect of the whole exception: the
interrupted program continues with the same registers, flags, ITSTATE and place, and only memory, trace and read count differ. The
system rule takes the main loop's invariant, that effect, and a bound after which the invariant is back. The proof of
the system uses these contracts only. It does not look at the code of the parts again.

## What is assumed about the hardware

- The instruction model, exception entry and return ([semantics](semantics.md)). Registers that the architecture
  leaves UNKNOWN after exception entry keep their value.
- Flash (2 MB at 0x08000000, also visible at 0) holds the ELF's bytes and nothing writes to it. VTOR is 0 after reset.
- 192 KB SRAM at 0x20000000. Any access outside flash, SRAM and the peripheral ranges is a fault in the model.
- A peripheral access has no effect on the program other than the value a read returns, and SysTick exceptions come
  only after the program enabled them. No other exception, no fault and no debug event comes from outside.
- The gaps count instructions, not cycles. That a real SysTick leaves 29 instructions between two ticks is an assumption (it
  counts 16,000 cycles here).

Not covered: time, the electrical side, clocks that are off (the model does not know that a port ignores writes without its
clock), and more than one exception source.

## Checks

```sh
lake build Stm32 Programs board                      # proofs, under a minute
lake env lean tests/embedded/Axioms.lean
python3 tests/embedded/replay.py .lake/build/bin/board --qemu
sh tools/embedded/frozen.sh PROGRAMS_DIR PRIVATE_DIR  # contracts that are kept outside this repository
```

`replay.py` compares the events of the model, and the output of `echo`, with Unicorn, and those of the SysTick program with qemu's STM32F405, where the
machine's own timer and interrupt controller take the exceptions. That machine has less SRAM, so the initial stack
pointer is changed there. Results are in `evidence/programs-dev.json`.

To add a program: `tools/embedded/image.py` writes `Image.lean`, `tools/embedded/Listing.lean` prints the lines of `Code.lean`.
The kernel checks both kinds of facts, and `image.py --check` compares the bytes with the ELF.

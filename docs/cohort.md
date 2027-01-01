# The shared cohort on Cortex-M: import, replay and the call contract

This covers measures 2 and 3 of the CC2Lean scorecard on the 50 development functions, each built for ARMv6-M
and ARMv7-M, and the definition that every later proof uses. Results are in `evidence/cohort-dev.json`.

## Reproduce

The frozen cohort is not in this repository. Give its folder and the pinned project sources:

```sh
python3 $CC2LEAN_COHORT/fetch_sources.py $CC2LEAN_SRC
pip install unicorn==2.1.4 capstone pyelftools
CC2LEAN_COHORT=/path/to/cohort/dev-v1 CC2LEAN_SRC=/path/to/sources python3 bench/run.py
```

The builds need clang and lld 18.1.3 and rustc 1.100.1 with both `thumb` targets. `bench/manifest.json` holds flags,
versions and the SHA-256 of every ELF, and the run stops if a rebuilt ELF differs.

## Steps

1. **Build** (`tools/cohort/build.py`). The kit's flags, linked with `bench/image.ld`. C uses the kit's support code, and
   both languages use Rust's `compiler_builtins` for division and similar helpers. A symbol that nothing defines is linked to an
   address outside the image and named in the manifest.
2. **Import** (`tools/cohort/importer.py`). Follows the code of the final ELF from its entry through branches, calls, jump
   tables, literal pools and pointers in data. An indirect call can go to every function whose address is taken in reached
   code or data, and all of these are imported. If no address is taken, the call has no possible target, and the row counts it as
   dead. The importer refuses an instruction outside the frozen profile, an indirect jump it can't resolve, and a missing
   symbol that reached code uses.
3. **Byte check** (`tools/cohort/check_image.py`). Reads the ELF and the Lean text again with no code from the importer, the list of writable sections (`startData`) included.
4. **Replay** (`ReplayMain.lean`, `tools/cohort/calls.py`). Each frozen input becomes a call at seeded addresses of any
   alignment, with random values in all registers and flags that the convention leaves open. Unicorn and the Lean model must
   agree on the exit, all of r0 to r12, SP, LR and the flags, every byte of the regions, the stack and the image's data, and all other
   mapped RAM must be unchanged. The contract's `post` and the other exit clauses are evaluated on the model's outcome and counted apart.

Unicorn runs without hooks. In version 2.1.4 a hook that fires inside an IT block leaves a stale ITSTATE, and code
after the next branch is then skipped. The model's memory map holds only the ranges of the call, so any access outside
them, or outside the imported bytes, is a fault in the model.

## The call contract

`CortexM/Machine/Aapcs.lean` defines `MeetsContract`. A theorem of this form covers:

| Clause | Content |
|---|---|
| Inputs | All that the contract intends, at all addresses that don't overlap, wrap or equal 0, at any alignment |
| Entry | Arguments in r0 to r3 and on the stack, SP a multiple of 8, LR a Thumb address outside the call's memory, Thread mode, no IT block, image data as in the ELF |
| Run | Reaches the return address in finitely many steps with no fault, host call or unsupported instruction |
| Exit | Result in r0 (and r1), extended if below 32 bits, `post` true, r4 to r11 and SP restored, system state and device trace unchanged |
| Frame | Memory outside the writable regions, the stack of the call and the image's writable data is unchanged |

`CortexM/Machine/Entry.lean` proves that an entry state exists whenever the addresses fit, so one decidable check per
function (`Callable`) shows that its theorem is not empty.

**Assumed, not proved:** the regions and the stack are ordinary RAM, division by zero gives 0 and unaligned word access is
allowed on ARMv7-M (both as after reset), no interrupt changes the call's memory, and the model matches the processor. A function may
change its image's writable data, such as the kit's allocator arena, so `MeetsContract` for an image with such data is about a first call.
`MeetsContractAnyData` (`CortexM/Machine/AnyData.lean`) is the same claim for any contents of that data at entry.

Five more points to know when you read a theorem:

- **Stack:** every claim assumes 8192 bytes of free stack below SP. The number is part of the signature.
- **Empty regions:** a pointer to a region of length 0 is assumed to be non-null, like any other. A caller that passes a null pointer with length 0 is not covered.
- **Read-only regions:** a function may write to one if it restores the bytes before it returns. The theorem speaks about the state at the return.
- **Exclusive monitor:** a function may leave it open at return. A `STREX` that matches the open `LDREX` never fails in the model, while a
  processor is allowed to refuse the store for no visible reason. A theorem therefore doesn't cover such a refusal, nor does it show that
  a loop that retries until the store succeeds ends on hardware.
- **Structs passed by value** can't be stated in a signature. Pointers to structs are regions of bytes.

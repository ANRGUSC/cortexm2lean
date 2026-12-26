# Whole-function proofs

`tools/prove` turns a linked Thumb ELF, a signature and a contract into the theorem
`MeetsContract image signature contract` ([meaning](cohort.md#the-call-contract)): for every intended input, every valid
placement and every entry state, the compiled code returns without a fault and the contract holds. Lean's kernel checks
it, with the axioms `propext`, `Classical.choice` and `Quot.sound` only. No `native_decide`, no `bv_decide`.

```sh
lake build CortexM.Prove
python3 -m tools.prove --elf examples/functions/elf/clamp_u32-armv7m.elf --profile armv7m \
  --signature examples/functions/contracts/clamp_u32.json --contract examples/functions/contracts/clamp_u32.lean \
  --name clamp_u32.contract --out build/clamp        # exit code 0: proved
python3 examples/functions/run.py                    # all 12 example functions on both profiles
```

## How it works

1. `Start.lean`: one theorem reduces `MeetsContract` to a goal `WP E G r pc f it C Q`. Memory is a list `G` of
   segments (image data, stack, one per region) with contents `C`, each a base with the stores on top.
2. `Rules.lean`: one lemma per instruction form about `WP`, proved once from the machine model.
3. `Exec.lean`, `Drive.lean`: a tactic that applies the lemmas from the entry to the return address. It keeps values in a
   linear normal form, shows each access to be inside a segment with `omega`, and splits the path at a condition that the
   facts don't decide. Loops are unrolled, so only loops whose end follows from the facts and the path are possible.
4. `Main.lean`: at the return address, the remaining goals are about values and lists. They are closed by unfolding
   the contract, linear arithmetic, bit by bit comparison, truth tables, or enumeration.
5. `Truth.lean`, `TruthTac.lean`: goals and conditions on at most 20 input bits are checked for all inputs at once. A
   truth table is one number with a bit per input, so the kernel's built-in arithmetic does the work. Tables in the image, shifts, sums and
   comparisons are covered, and facts such as `n ≤ 32` reduce the bits of an input.
6. `Floor.lean`: sums, products, quotients and remainders by constants in one normal form over the integers. Carries
   become quotients, a multiplication by a rounded inverse becomes a division, so arithmetic on 64 or 128 bits in words is compared
   with one number.
7. `Refute.lean`: `refute_contract` looks for an input at the edges of the parameter types on which the code violates the
   contract and proves `¬ MeetsContract ..` by running it in the kernel. `refute_contract_with` takes a given input.

Nothing in the rules or tactics names a function. If a step has no rule or a goal stays open, there is no theorem, and
the tool reports the cause.

## Results

`evidence/proofs-dev.json` has the label, time, memory, axioms or cause for each of the 50 development functions on both
profiles. Labels are `unconditional` (proved), `contradicted` (the negation is proved: the code disagrees with its documentation)
and `inconclusive`. Reproduce with `bench/prove.py` after `bench/run.py`. Each row has the time limit it was measured with (`limit_s`):
rows with a result were measured with 300 s, most open ones with 60 s on an earlier version, so an open row can still close.
Three refutations with a given input need more than 6 GB in the kernel and are stopped by the system, so they count as open here.

Four functions have an input written by hand on which the code should fail (`CC2LEAN_COUNTEREXAMPLES` names the file, which
like the contracts is not in this repository). The kernel accepts the proof for one of them, D13, on both profiles. For D12, D14 and
D15 Lean runs out of memory or time, so they count as `inconclusive`. For D35 the tool finds the input by itself, and that proof is
accepted too. So two functions per profile are `contradicted`.

## Limits

- Loops need a bound that follows from the contract and are unrolled, one path per count. Two nested or consecutive loops
  over 32 or more items come close to the limits of 5 minutes and 6 GB. There is no loop invariant.
- A result that depends on more than 20 input bits through a table or a mix of sums and bit operations stays open.
- Tables at an index that isn't bounded, for example by a first table, are not supported.
- Linked data in a region (trees, reference counts) is only followed as far as the facts give literal offsets.
- No rule yet for `LDREX`/`STREX`, and no indirect call through a pointer that isn't known.
- What the theorem assumes about hardware and callers is listed in [cohort.md](cohort.md#the-call-contract).

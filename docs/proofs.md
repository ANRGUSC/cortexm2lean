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
   the contract, linear arithmetic, bit by bit comparison, or enumeration of at most 16 input bits.
5. `Refute.lean`: `refute_contract` looks for an input at the edges of the parameter types on which the code violates the
   contract and proves `¬ MeetsContract ..` by running it in the kernel. `refute_contract_with` takes a given input.

Nothing in the rules or tactics names a function. If a step has no rule or a goal stays open, there is no theorem, and
the tool reports the cause.

## Results

`evidence/proofs-dev.json` has the label, time, memory, axioms or cause for each of the 50 development functions on both
profiles. Labels are `unconditional` (proved), `contradicted` (the negation is proved: the code disagrees with its documentation)
and `inconclusive`. Reproduce with `bench/prove.py` after `bench/run.py`.

Four functions have an input written by hand on which the code should fail (`CC2LEAN_COUNTEREXAMPLES` names the file, which
like the contracts is not in this repository). The kernel accepts the proof for one of them, D13, on both profiles. For D12, D14 and
D15 Lean runs out of memory or time, so they count as `inconclusive`. For D35 the tool finds the input by itself, and that proof is
accepted too. So two functions per profile are `contradicted`.

## Limits

- Loops with a bound that depends on the input need one path per count, so functions on long inputs reach the time limit.
- Values that go through a table or many bit operations are only compared bit by bit or by enumeration.
- No rule yet for `LDREX`/`STREX`, and no indirect call through a pointer that isn't known.
- What the theorem assumes about hardware and callers is listed in [cohort.md](cohort.md#the-call-contract).

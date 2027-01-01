# Whole-function proofs

`tools/prove` turns a linked Thumb ELF, a signature and a contract into the theorem
`MeetsContract image signature contract` ([meaning](cohort.md#the-call-contract)): for every intended input, every valid
placement and every entry state, the compiled code returns without a fault and the contract holds. Lean's kernel checks
it, with the axioms `propext`, `Classical.choice` and `Quot.sound` only. No `native_decide`, no `bv_decide`.

A theorem about no input would be true and worthless. So the tool also proves `Callable image signature contract`: some input that the
contract allows fits into memory. It looks for one at the edges of the types, or takes yours (`--witness`). If it has none, the label is
`inconclusive` and says that the theorem might be empty. Before any proof, a second reader compares the bytes of the image with the ELF.

**Globals.** `MeetsContract` starts with the values that the ELF gives to writable globals. If the image has such data, the tool first tries
`MeetsContractAnyData` (`CortexM/Machine/AnyData.lean`): the same claim for any bytes in them, from which `MeetsContract` follows. Only that one is
`unconditional`.

If only `MeetsContract` can be proved, the tool derives a theorem with one fixed premise from it, `MeetsContractStartData image startData signature
contract` (`CortexM/Machine/StartData.lean`): the claim for any data, for the entry states in which every writable section of the ELF, `.data` and `.bss`
alike, holds its start values, whole. The label is `start-data`, a class of its own beside `unconditional` (scorecard v1.1, 2026-12-31). The premise is
the same for every function. `MeetsContract` fixes only the ranges that the code of one function reaches, so it is not that premise.

- The importer writes the list `startData` into the image module from the section headers alone. `check_image.py` reads the headers again with code of
  its own and refuses any other list.
- The kernel evaluates that every byte that `MeetsContract` fixes lies in a chunk of the list with the same value (`within`).
- A witness shows that an allowed input fits into memory beside all of these sections (`CallableStartData`), so the premises can be met.
- The row keeps the cause why the claim for any data failed (`any_data`).

The label stays `conditional`, and the row says why (`start`), where that theorem can't be derived: a writable section is thread-local, not in one
writable segment or overlaps another; a reached range covers padding between two sections, which the importer joins over gaps of up to 3 bytes; no input is
shown to fit beside the sections; or the time or memory limit ends one of these small theorems. The witness of `MeetsContract` is compiled before them, so the
label `conditional` doesn't depend on them. `tests/fixtures/startdata` has these cases.

The theorem covers a call in a state where the image's initialised memory has not changed since it was loaded. It says nothing about other start states,
nothing shows that a caller is in such a state, and a function that changes this memory leaves the premise false for the next call.

**The judge.** A contract is a Lean file, and a Lean file can change what later text means, `#print axioms` included. So the label doesn't come from
Lean's output. `checkproof` (`CheckMain.lean`), a separate process, reads the compiled theorem as plain constants, without the contract's syntax or
initialisers. It has the kernel check the image, the contract and the proof again on top of the library alone, compares the type of the
theorem as an expression with the claim about the image, signature and contract of the expected modules, and collects the axioms itself. It also decides
the label, from the attempt (to prove or to refute) and all theorems of the call: `start-data` belongs to the one statement with the generated list, beside its
witness. A theorem with another list or with hypotheses in front of the claim is `conditional`, with the reason. A true theorem that doesn't belong to the attempt gives no
label. Lemmas in `CheckMain.lean` state this, and that no label of an older claim has changed. Hashes show that
the compiled library, the judge and the image didn't change while the contract was compiled. A contract still runs as code while Lean
compiles it, so compile only contracts that you would run.

```sh
lake build CortexM.Prove checkproof
python3 -m tools.prove --elf examples/functions/elf/clamp_u32-armv7m.elf --profile armv7m \
  --signature examples/functions/contracts/clamp_u32.json --contract examples/functions/contracts/clamp_u32.lean \
  --name clamp_u32.contract --out build/clamp        # exit code 0: proved
python3 examples/functions/run.py                    # all example functions, all but four of them on both profiles
```

## How it works

1. `Start.lean`: one theorem reduces `MeetsContract` to a goal `WP E G r pc f it C Q`. Memory is a list `G` of
   segments (image data, stack, one per region) with contents `C`, each a base with the stores on top.
2. `Rules.lean`: one lemma per instruction form about `WP`, proved once from the machine model.
3. `Exec.lean`, `Drive.lean`: a tactic that applies the lemmas from the entry to the return address. It keeps values in a
   linear normal form, shows each access to be inside a segment with `omega`, and splits the path at a condition that the
   facts don't decide. Loops are unrolled, unless step 10 is needed and applies. What the
   conditions of a loop say about its counter is kept as one lower and one upper bound. After a split, each path is a theorem of its own,
   and the paths of a split run on both cores: at most one path at a time runs in a second thread. The main thread keeps a path that can come back to the
   split, read off the branches of the code (`longLast`), and the others go to the thread: they end soon, and the next split finds it free. A way back through the head
   of a loop with a summary (step 10) doesn't count, since the path ends there. The order
   decides where a path is proved, and with that also what it can use: all paths share the counters of trial runs for loops (`usher` and `parcels` in the examples have a split of each kind). That thread leaves out the kernel, and the
   main thread has the kernel check every theorem it hands back. This happens as soon as the thread is done, and its environment is then
   dropped: kept until the end, the environments of all paths reached the memory limit. When a path in a thread fails, the
   others stop and its error is the one reported; after a failure in the main thread, the thread is told, and waited for if another run follows (steps 10 and 12). When a split replaces a word by one of its values, a fact that is false for this value ends the path.
4. `Main.lean`: at the return address, the remaining goals are about values and lists. They are closed by unfolding
   the contract, linear arithmetic, bit by bit comparison, truth tables, or enumeration.
5. `Truth.lean`, `TruthTac.lean`: goals and conditions on at most 24 input bits are checked for all inputs at once. A
   truth table is one number with a bit per input, so the kernel's built-in arithmetic does the work. Tables in the image, shifts, sums and
   comparisons are covered, and facts such as `n ≤ 32` reduce the bits of an input. Equal tables are one object in all proofs of a function
   (`shareTables`), so that Lean writes each of them to the compiled file once. The proof term and what the kernel checks stay the same.
6. `Floor.lean`: sums, products, quotients and remainders by constants in one normal form over the integers. Carries
   become quotients, a multiplication by a rounded inverse becomes a division, so arithmetic on 64 or 128 bits in words is compared
   with one number. Divisibility tests that a compiler wrote as a product, a rotation and a comparison become `x % d = 0`.
   The steps of the normal form are proved without search where that is possible. A linear identity is proved by reflection
   (`lin_eq`: the kernel adds up the coefficients of both sides). A bound, such as "this remainder is below the divisor", first gets one
   inequality for each unknown (`sweep`): a quotient `f = r / d` is either left as an unknown in its range or replaced through one side of
   `d f ≤ r < d f + d`, whichever the bound needs. Only if that is not enough does the linear solver get all facts about all quotients, as
   before. With all facts, a chain of carries over five words (example `scale_e19`) passed the memory limit. Of the examples of this kind only
   `scale_e19` needs the route: `to_micros` and `micros96` are also proved without it, about three to four times slower.
   An output word is compared with the contract's number in one claim. The claim is stated in words if the code loads words, and in
   bytes if a byte of a word also occurs alone, as in code that loads byte by byte or multiplies 16-bit halves (ARMv6-M has no wide multiply).
7. `Wire.lean`: words whose bits are only moved around (shifts and rotations by constants, masks, fields, extensions, bytes or
   words put together, exclusive or). `nb` computes where each bit of such a word comes from, the kernel evaluates it, and two words
   with the same bits are equal. A 64-bit value is two words here, so a goal about `hi ++ lo` and a result built from the two registers
   meet in this form. If the bits can't be followed down to the variables (a sum, a product, an or of overlapping parts), the largest
   parts that both sides have in common count as inputs. Exclusive ors of widened or joined words, and of three or more whole words,
   are also named alike on both sides for linear arithmetic: in the smallest width, operands sorted.
8. `Refute.lean`: `refute_contract` looks for an input at the edges of the parameter types on which the code violates the
   contract and proves `¬ MeetsContract ..` by running it in the kernel, up to 2000 steps in one piece.
9. `Chunks.lean`: `refute_contract_with` takes a given input, and its run may be long (up to 100000 steps). Every 250 steps the state is
   written out as numbers: the registers, PC, flags, Q, ITSTATE, and the bytes stored so far, one entry per address. Each piece is a lemma
   of its own that the kernel evaluates from one written-out state to the next, so neither its memory nor its time depends on the steps
   before it. The instructions of the run are decoded once. What is not written out (mode, masks, exclusive monitor, device reads and
   trace) is proved to stay as at entry, once for all instructions, for a call without device regions in Thread mode.
10. `Loop.lean`, `LoopTac.lean`: loops whose number of iterations is an unknown word. The only induction is the lemma `count_up`: if one
    iteration leads from index `i` to `i + 1` or out of the loop, for every `i`, then the state at the start is fine. That `i + 1` doesn't wrap is
    proved in the iteration, so the loop also ends. Trial runs of one iteration, which are thrown away, suggest what to claim at the head
    of the loop: registers that grow by a constant per iteration, other registers that can hold anything, at most one store per
    segment and iteration, each next to the last one, and bounds on `i` read off the condition to stay in the loop. `fill off n g f`
    describes what such a loop has stored: `n` bytes from `off` on are a function `g` of the index, the others are as before. A trial run is
    only a guess: the claims are proved with the lemmas of `Loop.lean`, and the kernel checks them. Summaries are the last resort: a function is first
    run without them, and once more with them, inside the same time limit, if that fails and the code has a loop of a suitable size, or if a path comes back to a loop whose
    exit was open, the loop has a summary, and no bound of 64 iterations follows from the facts, where the bounds of the loops that this path has unrolled before are multiplied. The second run also summarises loops with a
    literal count of 32 or more. The search is limited: 4 trial runs for a branch in the first run, at most 6 attempts to classify the registers, a loop is asked again at most 4 times on a path if a trial waits for a case split, and for one trial
    four times as many steps as the loop has instructions. The last message of a proof says how many summaries it used.
11. `Cells.lean`, `LoopCell.lean`: a second shape for step 10, tried where that one finds no plan: loops that keep their counter in memory and
    wait until it meets a value. Each iteration stores once to the same literal place of a segment, a byte or a word, and the stored value is
    linear in the index. The state at the head is the contents before the loop with one such store on top. The bound comes from the condition to
    stay in the loop, "the counter is not `y`", also where only the low bits are compared. The same induction proves that the counter meets `y`,
    so the loop ends. It has no summary if the bound is not kept (a step of 2, for example), if there is a second store to the segment, or if the
    end changes; `tests/fixtures/meters` has such loops. A counter whose value before the loop is unknown (an input, or a byte that the
    contract leaves open) gets no summary either: the start has to be a literal, given by the code or by an equation
    of the byte in the contract (`level == 255` in the example `dim_lamp`; the same said of `level.toNat` was not enough). When this shape starts the second run, the other loops with at most 64 iterations are
    unrolled as before. A loop that tests its flag at the top, so that the last iteration comes back to the head, has no summary yet.
12. `otherRun` and `joinCall` in `Main.lean`: a second way for functions with many paths. A branching routine that is called twice multiplies its
    paths with themselves and with everything after it: a count of leading zeros in software has one path for each count, 32 or 33. Paths are
    always proved one by one first. When 16 of them have ended (`pathsFirst`) and the function has called a small routine without loops, calls and
    memory accesses other than its own `push` and `pop` (`leafRoutine`: at most 64 instructions, checked on the image), the whole goal is tried
    once more from its start in a run of its own, which joins the paths of such a routine at its return. If that run has the proof, it is
    the proof. If a goal stays open in it, or after 90 seconds (`otherSeconds`), nothing is left of it, its thread has stopped, and the proof path by path goes on where
    it was. So a function that is proved path by path is still proved that way, as long as the time is enough for both.
    The join: if the paths of the routine end in states that differ only in the result, in the registers r1 to r3
    and r12 and in the flags, and the result is on every path the same value, or on every path the count of leading zeros of the argument
    (`BitVec.clz`, the value of the CLZ instruction, which ARMv6-M does not have), the rest of the function is proved once, for that result and for
    any values of those registers and flags, as a theorem of its own, and each path of the routine ends with it. That the result is the count
    is proved on each path from its facts: they bound the argument between two neighbouring powers of two (`clz_of_range`), or below 1
    (`clz_of_zero`); a path that leaves the highest bit open is proved in two cases. The argument has a name of its own while the routine
    runs, so that what a path learns about it replaces no fact of the caller. If the paths don't fit, this call is run path by path in that run too.
    For the linear solver an or of such a count with a field above it is a sum (code without the instruction adds 32 with an or).
    Example `all_short`: three calls of such a routine, about a minute; without the join the time limit. The join forgets what each path knew about
    the result and what it left in r1 to r3 and r12, so it can't prove everything: `spare_pair` and `spare_lanes` need the value on each path,
    `two_gears` reads r1 after the call, and `two_prices` gets a 64-bit result, whose upper half is in r1. These four are proved path by path.

13. `Blocks.lean` and the block rule in `TruthTac.lean` (`blockVals`), a port of the rule in ARM2Lean: a value read from a constant table at an
    index of more than 12 bits, directly or through a first table (`zone_price[seat_zone[seat]]`). Its truth table is not built entry by
    entry. The inputs are cut into blocks of `2 ^ o` consecutive values, inside a block the index runs through consecutive entries, and so the
    block is a stretch of the bit planes of the table. The kernel compares stretches (`TV.blk`): one pass over the entries, 512 in one check, and
    one over the blocks, 128 in one check. The kernel keeps every number of a check until its end, so each check is a theorem of its own.
    The bytes of a table are one number (`Packed`) and a read is a shift and a mask. What is done with the entry afterwards (a read of a further
    table, sums, products, bit fields) has to be a function of the index alone.
    The loads: a table inside one piece of the image needs no enumeration (`codeHas_tab`), an entry is at most the largest entry of its table
    (`packed_le`), which bounds the index into the next table, and the index of a long table is bounded from its parts, one lemma for each
    operation (`numberUpper`).
    For an input beyond everything that a contract lists, the contract is evaluated as it stands: bounds decide its comparisons (`boundsDecide`).
    These rules are a fallback. For a load, the step is first tried without them, and its case split over the values of a small input too; only if
    nothing of that applies is the same step tried once more with them (`stepPaths`). The goals at the end of a path try them after steps 4 to 7.
    Only a path that already needed them for a load tries them first there (`cm_post_table`).
    Examples: `gauge_volume` (one table of 5000 entries), `seat_price` (a table whose entries pick the entry of another). `organ_wind` and
    `organ_puffs` read a table at a product of a small input and have to stay proofs value by value.
    With `CMLOG=FILE`, `CMSYNC=1` logs the time of the kernel for each of these theorems.
14. The late run (`lateTry` and `pathEnd` in `Main.lean`): one more way for a function whose loops multiply. Unrolling one loop makes at most 64 paths
    (`unrollLimit`). If more than 64 paths have ended and a loop that has a summary was unrolled, something else multiplies that loop: a second loop
    over the same length, or a case split before it. Then the whole goal is tried once more from its start, with summaries from the first loop on. If that
    run has the proof, it is the proof. If a goal stays open in it, or after 150 seconds (`lateSeconds`, the run of step 12 included if both are tried), nothing is left of
    it and the proof path by path goes on where it was. So a function that is proved path by path is still proved that way, as long as the time is enough for both.
    Two rules are on in this run only. Words are kept in the normal form of their bits (the rules of `Wire.lean`, which elsewhere are used for goals): a tag
    in the low bits of a shifted length is then the number it is, and a jump on it needs no case for each length. And after a loop, equations of words that
    hold for every value, such as `n - (n - 1) = 1`, are dropped (`dropIdentities`): they say nothing, and each remainder in them is one more case for the
    linear solver. The run can't prove everything that unrolling proves, which is why it comes second.
    `tests/fixtures/late/lanes.c` is a case split in front of a loop of at most 40. Its post is `true`: it only asks which run finishes. On ARMv7-M the log reaches path 65 and then says `proved by the late run` (34.1 s, 1622 MB, unconditional, standard axioms). `soup_pot` ends by path 6 and is proved by the ordinary summary run, so it does not exercise this one.

14. `Runs.lean`: a contract that gives a number by sorted runs, a list of pairs (start, value) of which the last one that starts at or before
    the input counts. Read one comparison at a time, 1500 runs at 19 input bits would be 1500 numbers of 64 KB. Here the whole fold is one step
    function. Its truth table is written down directly, and the kernel compares it with 128 runs in one check (`runsOk`, `TV.runs`). Left folds are
    read, with either way to write the condition, over one list, joined lists or a list of lists, and the search for the last run from the end
    (`runs.reverse.find?`). The argument has to be the input itself; otherwise the runs are read one comparison at a time, as before.
    `Runs.lean` knows nothing of the machine and is the file of ARM2Lean, as is most of the tactic around it.
    A result that isn't a number, such as bytes picked by such a number, is cut in two (`cutProve`): the one value of a table through which the input
    reaches the result is found, and the number of the contract that agrees with it; both are proved equal for all inputs, and then the kernel tries
    each of the few values. For inputs past the last run, bounds give the number (`boundsProve`).
    The loads: only the entries at the stride of the index count for a bound, as in a table of records of which one small field is read
    (`packed_le_step`). The stride is proved for any value of the tables, without the image in the theorem (`overReads`): with a read of a large
    image in it, one such proof filled the kernel's memory.
    For a contract with 256 list elements or more these rules come before steps 4 to 7, which would unfold the lists into one term; elsewhere they
    come after them. Examples: `tier_small`, `tier_staged`, `tide_mark`, and `crane_reach` for the stride. `ctl_small`, `ctl_mask` and `seat_zone`
    need none of this and proved before.
15. `RoundWords.lean`, `Rounds.lean`: contracts that walk through rounds. Such a contract says by a recursive definition what a loop does (a state, a
    step, a test whether to go on), and often only its precondition bounds the number of rounds. Unrolled, a round holds the terms of all rounds before
    it, and the contract holds them again in its own words. The run by rounds keeps them apart. At the head of a loop and before each branch every
    computed value gets a name, so a round is written with the names of the round before; a word of the input gets one when it is loaded, also where
    the code puts it together from bytes. A number of the contract is replaced by the word of the code, or the pair of words, that has the same value
    on eight made-up inputs. That is a guess: it is proved as a closed theorem about one round, which later rounds and other paths use again.
    The contract is not unfolded as a whole but evaluated from the outside in, as far as the tests of the path decide it, and the precondition a
    round further at each head. After the last round that it allows it is `False`, which closes the path.
    A test that the facts don't decide is the expensive case, because linear arithmetic can search for very long before it gives up. So inputs are
    made up first: if some that satisfy all facts make the test true and others make it false, it is open and nothing is asked (`openByExample`). Inputs for a rare
    answer, such as `t % 2 ^ 32 < 16`, are built bit by bit from the lowest up. No proof rests on any of these inputs.
    This run is a fallback, for a function whose precondition uses a recursive definition and whose image has a loop (`roundsMayHelp`). `tools/prove`
    first tries such a function like every other, but that process ends after 40 s, at 3000 MB, or when the proof fails (`cm.limit`). Then the
    run by rounds follows in a process of its own, for 110 s (`prove_contract_rounds`), and if it finds nothing and the first try was ended by its limit, the
    function is tried like every other again in the time that is left. They are separate processes because Lean's linear arithmetic never looks at an interrupt, and a
    stopped run would keep its memory. `rounds_seconds` in a row is the time of the run by rounds. Other functions have no such limit. The tactic
    `prove_contract` alone, without `tools/prove`, has none either and doesn't try rounds.
    The way of working is that of ARM2Lean; the pairs of words are new here. Examples: `scarf_rows`, `ball_drop`, `echo_count`, and on ARMv7-M
    `tile_square` (all by rounds); `ctl_peel` and `ctl_coins` are of the same kind and prove without.

Nothing in the rules or tactics names a function. If a step has no rule or a goal stays open, there is no theorem, and
the tool reports the cause.

## Results

`evidence/proofs-dev.json` has the label, claim, time, memory, axioms or cause for each of the 50 development functions on both
profiles, with the hashes of ELF, signature and contract, the commits of prover and runner, and the limits. Labels are `unconditional` (proved, and
not empty), `start-data` (proved from the start values of all writable sections of the ELF, and not empty), `conditional` (proved with another premise), `contradicted` (the negation is proved: the code disagrees with its documentation) and `inconclusive`. Counts are in
[scorecard.md](scorecard.md).

```sh
export CC2LEAN_COHORT=/path/to/cohort/dev-v1 CC2LEAN_SRC=/path/to/sources CORTEXM_WORK=/path/to/work
python3 bench/run.py              # builds and imports the images
python3 bench/prove.py            # proves; --new keeps rows with the same inputs, prover and runner, so it resumes a stopped run
```

The limits are 2 cores, 6 GB and 5 minutes per function. Every 50 ms the resident memory of the whole process tree is added up, and a
function above the limit is stopped with the cause `memory limit`. Proof, witness and search for a counterexample are inside the 5 minutes. The
judge's second look at a finished theorem is not: its time is in the rows as `check_seconds`. Import and the compiling of image and contract
aren't counted here either; they take a few seconds.

**Another cohort or side.** `CC2LEAN_SIDE` names the side: the list `<side>.json` and the folder `contracts/<side>/` of the cohort. Function
names can be anything. The first `bench/run.py` makes the manifest of a side that was never built. `CORTEXM_EVIDENCE` puts the results into
another folder. For a side other than `dev`, results, manifest and output hold ids, numbers, hashes and general causes: no names of symbols, projects or
macros, no messages of compilers, no contract text. All of that stays in `CORTEXM_WORK`. If something fails for one function, that is
the cause of its row, and the run goes on.

**Counterexamples.** For a function without a proof the tool tries inputs at the edges of the types. `CC2LEAN_COUNTEREXAMPLES` names a file with
inputs written by hand for functions of the development side, as JSON `{id: {"scalars": [..], "regions": [[bytes], ..]}}`; like the contracts it
is not in this repository. For a function in that file no proof is tried: the run on the given input is checked in pieces (`Chunks.lean`).
`python3 -m tools.prove ... --counterexample '{"scalars": [300], "regions": ["ff.."]}'` does the same for one function of your own.

## Limits

- A function that needs loop summaries (step 10) is first run without them until that run fails. How soon it fails depends on the order of the paths
  (step 3), so a change of that order makes some of these functions faster and others slower.
- The attempt with joined paths (step 12) costs a function that is proved path by path up to 90 seconds of its five minutes, if it has at least 16 paths
  and calls such a routine. A function that is proved path by path in more than about 200 seconds can reach the time limit because of it.
- The paths of a called routine are joined only for the two kinds of result in step 12. A routine whose result is another function of its
  argument (a table of cases, a division), that reads or writes memory, loops, calls, or has more than 64 instructions keeps one path for
  each of its ways, and a routine that takes its argument in another register than r0 can only be joined if all its paths return one value.
  On ARMv7-M a compiler writes such a routine with IT blocks, which are not paths, and `leafRoutine` does not accept CBZ.
- A loop with an unknown number of iterations has a summary if its registers and stores have the shape in step 10, it stays inside a
  stretch of at most 64 instructions with at most 4 branches, calls nothing, and is left by a comparison of 32-bit words that is linear in the index, or by a byte of a region that equals a literal,
  if the contract speaks about the first such byte as `List.idxOf`. The last kind covers the search for a terminator. Fills, copies and bytewise changes
  in place are of this kind (`fill_from`, `invert_into`, `flip_bytes`, `flip_text` in the examples, for buffers of any length).
- There is no summary for a value that is built up over the iterations (a sum, a checksum), for stores from high to low addresses, for several
  stores to one segment in one iteration, for a load of what the same loop has stored, for a loop with a function call in it, or for an address
  with a shifted index (`base + (i << 1)`, as compilers write it for halfwords): the shift is not read as a multiple. A loop `i <= n` was seen without a summary, too.
  Stores of 2 and 4 bytes per iteration are meant to work if the address grows by a constant, but no example shows it.
- Loops without a summary need a bound that follows from the contract and are unrolled, one path per count. Several consecutive ones with
  independent counts up to 64 or more exceed the 5 minutes.
- A result that depends on more than 24 input bits through a table or a mix of sums and bit operations stays open.
- Tables at an index of more than 12 bits need step 13: one input word with at most 22 open bits, an index that is linear in the low bits and
  in the entry of at most one first table, tables that are aligned and lie inside one piece of the image. An index that mixes two inputs is not covered.
- A contract with several thousand ranges that aren't sorted runs (step 14) doesn't fit into the memory limit, since each comparison at 21 input bits is a
  number of 262 KB. A few hundred fit.
- A wrong contract with more than a thousand runs is refused, but often only at the time limit: when the rules of step 14 find no proof, the older
  steps unfold every run.
- Contracts that walk through rounds (step 15): the numbers that they compute must be values of words that the code holds, up to 64 bits. At most 64 rounds.
  - A branch inside a round that is not the test of the loop doubles the paths with every round. ARMv7-M code often has an IT block there,
    which is no path. `tile_square` is proved on ARMv7-M and not on ARMv6-M.
  - A quotient of a pair of words that the code puts together from two shifted words (`x / 8` with 64-bit `x`) is not recognized under a sum with
    borrows, so `pond_days` (`tests/fixtures/rounds`) stays open on both profiles. On ARMv6-M it also loads a word through a pointer, for which the call contract promises no alignment.
  - What the order costs: if rounds don't prove a function of this kind and it needs more than 40 s without them, up to 150 s are gone before that proof starts
    again, and about 135 s are left for it. A function of this kind that needs longer than that the old way is lost.
- Linked data in a region (trees, reference counts) is only followed as far as the facts give literal offsets.
- `LDREX`, `STREX` and `CLREX` (with the byte and halfword forms) have rules outside IT blocks. The state of the local exclusive monitor
  is part of the proof state (`Env.mon`): a `STREX` needs the open `LDREX` of the same address and size on its path, as the machine model
  refuses any other, and then stores and returns 0; after `CLREX` or a finished pair it returns 1 without a store. At entry the monitor is
  unknown, so a `STREX` before any `LDREX` or `CLREX` has no rule. The theorem leaves the monitor at return unconstrained.
  A word or halfword exclusive at a pointer parameter can't be proved: the call contract allows any alignment, and the model faults on an
  unaligned one.
- No indirect call through a pointer that isn't known.
- The normal form of `Wire.lean` is used to close goals and inside linear arithmetic. The executor does not yet rewrite every value
  into it while it runs.
- A refutation needs an input on which the function returns and `post` is false. A fault, a run without end, or a run through `LDREX`,
  `STREX`, `CLREX`, `CPS` or `MSR` on the given input is not turned into a theorem.
- What the theorem assumes about hardware and callers is listed in [cohort.md](cohort.md#the-call-contract).

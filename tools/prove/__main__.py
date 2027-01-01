"""Prove that a function of a linked Thumb ELF meets its contract.

    python3 -m tools.prove --elf f.elf --profile armv7m --signature f.json --contract Contract.lean --name MyContract.contract --out build/f

The entry point of the ELF is the function. `f.json` is {"params": [{"kind": "u32"}, {"kind": "region", "mode": "inout"}], "returns": "u32"}.
Writes Image.lean and the theorems to --out. Exit code 0: the kernel accepts `MeetsContract ..`, and `Callable ..` for an input that the
contract allows, both with standard axioms only. The input is searched at the edges of the types, or comes from
--witness '{"scalars": [1, 2], "regions": ["00ff"]}' (regions in hex). Without one the theorem might be empty and the label is not
`unconditional`. If there is no proof but an input on which the code fails, the theorem is the negation and the label `contradicted`.
Such an input is searched at the edges of the types too. --counterexample (same form as --witness) gives one instead: then no proof is tried,
and the run on this input, which may be long, is checked in pieces.
Before the proof, a separate reader compares the bytes of the image with the ELF. If the image has writable data and the proof needs the
start values in the ELF, the label is `start-data`: the theorem then has one premise, that every writable section of the ELF holds its start values
at the call. It is `conditional` where that theorem can't be derived, and the row says why. The exit code is 0 for `unconditional` only. The label comes from CheckMain.lean, which reads the compiled theorem without the contract's
syntax."""
import argparse, hashlib, json, pathlib, sys
from .core import LIMIT_MB, LIMIT_S, Unprepared, decide, prepare, versions

a = argparse.ArgumentParser()
for x in ('elf', 'profile', 'signature', 'contract', 'name', 'out'):
    a.add_argument('--' + x, required=True)
a.add_argument('--witness')
a.add_argument('--counterexample')
a.add_argument('--seconds', type=int, default=LIMIT_S)
a = a.parse_args()
out = pathlib.Path(a.out).resolve()
elf = pathlib.Path(a.elf)
try:
    checked, before = prepare(out, elf, a.profile, json.loads(pathlib.Path(a.signature).read_text()), a.contract, 'Proof.Image', 'Proof.Contract')
except Unprepared as e:
    sys.exit(str(e))
call = None
if a.witness:
    w = json.loads(a.witness)
    regions, addrs, at = [bytes.fromhex(r) for r in w['regions']], [], 0x40000000
    for r in regions:
        addrs.append(at)
        at += (len(r) + 23) // 16 * 16
    call = w['scalars'], regions, addrs, 0x50002000, 0x60000000
data = '  data := []\n' not in (out / 'Proof/Image.lean').read_text()
given = None
if a.counterexample:
    w = json.loads(a.counterexample)
    given = f"{[int(x) for x in w['scalars']]} {[list(bytes.fromhex(r)) for r in w['regions']]}"
row, o, f = decide(out, 'Proof.Image', 'Proof.Contract', a.name, before, a.seconds, call, given, data=data)
row.update(elf_sha256=hashlib.sha256(elf.read_bytes()).hexdigest(), bytes_checked=checked, **versions(), limits={'seconds': a.seconds, 'memory_mb': LIMIT_MB})
print(o)
print(json.dumps(row), f)
sys.exit(row['label'] != 'unconditional')

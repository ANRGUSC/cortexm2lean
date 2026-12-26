"""Prove that a function of a linked Thumb ELF meets its contract.

    python3 -m tools.prove --elf f.elf --profile armv7m --signature f.json --contract Contract.lean --name MyContract.contract --out build/f

The entry point of the ELF is the function. `f.json` is {"params": [{"kind": "u32"}, {"kind": "region", "mode": "inout"}], "returns": "u32"}.
Writes Image.lean and the theorems to --out. Exit code 0: the kernel accepts `MeetsContract ..`, and `Callable ..` for an input that the
contract allows, both with standard axioms only. The input is searched at the edges of the types, or comes from
--witness '{"scalars": [1, 2], "regions": ["00ff"]}' (regions in hex). Without one the theorem might be empty and the label is not
`unconditional`. If there is no proof but an input on which the code fails, the theorem is the negation and the label `contradicted`.
Before the proof, a separate reader compares the bytes of the image with the ELF."""
import argparse, hashlib, json, pathlib, shutil, sys
from .core import LIMIT_MB, LIMIT_S, Image, Refused, ROOT, check_bytes, decide, lean, lean_module, prover, signature

a = argparse.ArgumentParser()
for x in ('elf', 'profile', 'signature', 'contract', 'name', 'out'):
    a.add_argument('--' + x, required=True)
a.add_argument('--witness')
a.add_argument('--seconds', type=int, default=LIMIT_S)
a = a.parse_args()
out = pathlib.Path(a.out).resolve()
out.mkdir(parents=True, exist_ok=True)
path = [ROOT / '.lake/build/lib/lean', out]
elf = pathlib.Path(a.elf).read_bytes()
try:
    im = Image(pathlib.Path(a.elf), a.profile).explore()
    text = lean_module(im, im.summary(), 'Proof.Image', signature(json.loads(pathlib.Path(a.signature).read_text())))
except Refused as e:
    sys.exit(f'unsupported: {e}')
checked = check_bytes(text, elf)
if isinstance(checked, str):
    sys.exit(f'image check: {checked}')
(out / 'Proof').mkdir(exist_ok=True)
(out / 'Proof/Image.lean').write_text(text)
shutil.copyfile(a.contract, out / 'Proof/Contract.lean')
for m in ('Image', 'Contract'):
    o, _, _, why = lean(['-R', out, '-o', out / f'Proof/{m}.olean', out / f'Proof/{m}.lean'], path, 120)
    if why:
        sys.exit(f'{m}: {o}')
call = None
if a.witness:
    w = json.loads(a.witness)
    regions, addrs, at = [bytes.fromhex(r) for r in w['regions']], [], 0x40000000
    for r in regions:
        addrs.append(at)
        at += (len(r) + 23) // 16 * 16
    call = w['scalars'], regions, addrs, 0x50002000, 0x60000000
row, o, f = decide(out, 'Proof.Image', 'Proof.Contract', a.name, path, a.seconds, call)
sha, commit = prover()
row.update(elf_sha256=hashlib.sha256(elf).hexdigest(), bytes_checked=checked, tool_commit=commit, prover_sha256=sha,
           limits={'seconds': a.seconds, 'memory_mb': LIMIT_MB})
print(o)
print(json.dumps(row), f)
sys.exit(row['label'] != 'unconditional')

"""Prove that a function of a linked Thumb ELF meets its contract.

    python3 -m tools.prove --elf f.elf --profile armv7m --signature f.json --contract Contract.lean --name MyContract.contract --out build/f

The entry point of the ELF is the function. `f.json` is {"params": [{"kind": "u32"}, {"kind": "region", "mode": "inout"}], "returns": "u32"}.
Writes Image.lean and the theorem to --out. Exit code 0: the kernel accepts the theorem with standard axioms only. If there is no
proof but an input at the edge of the types on which the code fails, the theorem is the negation and the label `contradicted`."""
import argparse, json, pathlib, shutil, sys
from .core import AXIOMS, Image, Refused, ROOT, lean, lean_module, prove, signature

a = argparse.ArgumentParser()
for x in ('elf', 'profile', 'signature', 'contract', 'name', 'out'):
    a.add_argument('--' + x, required=True)
a = a.parse_args()
out = pathlib.Path(a.out).resolve()
out.mkdir(parents=True, exist_ok=True)
path = [ROOT / '.lake/build/lib/lean', out]
try:
    im = Image(pathlib.Path(a.elf), a.profile).explore()
    text = lean_module(im, im.summary(), 'Proof.Image', signature(json.loads(pathlib.Path(a.signature).read_text())))
except Refused as e:
    sys.exit(f'unsupported: {e}')
(out / 'Proof').mkdir(exist_ok=True)
(out / 'Proof/Image.lean').write_text(text)
shutil.copyfile(a.contract, out / 'Proof/Contract.lean')
for m in ('Image', 'Contract'):
    o, _, _, why = lean(['-R', out, '-o', out / f'Proof/{m}.olean', out / f'Proof/{m}.lean'], path, 120)
    if why:
        sys.exit(f'{m}: {o}')
row, o, f = prove(out, 'Proof.Image', 'Proof.Contract', a.name, path)
if row['label'] == 'inconclusive':  # perhaps the code is wrong
    row2, o2, f2 = prove(out, 'Proof.Image', 'Proof.Contract', a.name, path, 60, refute='')
    if row2['label'] == 'contradicted':
        row, o, f = row2, o2, f2
print(o)
print(json.dumps(row), f)
sys.exit(row['label'] != 'unconditional')

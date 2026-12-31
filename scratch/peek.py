"""Run other tactics than the prover's on an own example: peek.py DIR NAME PROFILE TACTICFILE SECONDS. Output of Lean on stdout."""
import sys, json, pathlib, tempfile
sys.path.insert(0, '.')
from tools.prove import core
d, n, p, tac, secs = sys.argv[1:]
out = pathlib.Path(tempfile.mkdtemp())
core.prepare(out, pathlib.Path(d) / f'{n}-{p}.elf', p, json.loads((pathlib.Path(d) / f'{n}.json').read_text()), f'{d}/{n}.lean', 'Proof.Image', 'Proof.Contract')
t = core.theorem('Proof.Image', 'Proof.Contract', f'{n}.contract', 'meets', 'MeetsContract')
t = t.replace('prove_contract', pathlib.Path(tac).read_text().strip())
o, s, peak, why = core.compile_module(out, 'Proof.Image_meets', t, int(secs))
print(o); print('seconds', s, 'peak', peak, why)

"""Contracts for meters.c. `python3 meters.py OUT` writes them, and builds the ELFs with clang and ld.lld. The ELFs for ARMv7-M are kept here
for tests/test_prove.py."""
import json, os, pathlib, subprocess as sp, sys
D = pathlib.Path(__file__).resolve().parent
ROOT = D.parents[2]
# name: kinds of the parameters after the first region, precondition and postcondition as match arms, an allowed input, whether the contract is true.
# ARMv6-M faults on a word that is not aligned, and a contract can't ask for alignment, so `tickets` is true for ARMv7-M only.
CASES = {
    'tickets': (['u32'], '| [wanted], [t] => t == [255, 255, 255, 255] && wanted.toNat < 0xffffffff', '| [wanted], _ => o.ret == wanted', '[7], [[255, 255, 255, 255]]', True),
    'stairs': (['u8'], '| [goal], [s] => s == [0] && 0 < goal.toNat', '| [goal], _ => 2 * o.ret.toNat == goal.toNat', '[6], [[0]]', False),
    'bucket': (['u8'], '| [mark], [c] => c == [0] && 0 < mark.toNat', '| [mark], _ => 2 * o.ret.toNat == mark.toNat', '[8], [[0]]', False),
    'candles': (['region'], '| [], [a, b] => a == [255] && b.length == 1', '| [], [a, b] => a == b', '[], [[255], [200]]', False)}
TARGET = {'armv6m': 'thumbv6m-none-eabi', 'armv7m': 'thumbv7m-none-eabi'}


def write(out, name):
    kinds, pre, post, witness, _ = CASES[name]
    region = {'kind': 'region', 'mode': 'inout'}
    (out / f'{name}.json').write_text(json.dumps({'params': [region] + [region if k == 'region' else {'kind': k} for k in kinds], 'returns': 'u32'}))
    (out / f'{name}.lean').write_text(f"""import CC2Lean
open CC2Lean
namespace {name}
def pre (i : In) : Bool := match i.scalars, i.regions with
  {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  {post}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨{witness}⟩, by decide⟩
end {name}
""")


def build(out, name, profile):
    o = out / f'{name}-{profile}.o'
    sp.run([os.environ.get('CLANG', 'clang'), '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', f'--target={TARGET[profile]}',
            '-c', D / 'meters.c', '-o', o], check=True)
    sp.run([os.environ.get('LLD', 'ld.lld'), '-static', '--gc-sections', '--build-id=none', '-T', ROOT / 'bench/image.ld', '-e', name, '-u', name,
            o, '-o', out / f'{name}-{profile}.elf'], check=True)


if __name__ == '__main__':
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for n in CASES:
        write(out, n)
        for p in TARGET:
            build(out, n, p)

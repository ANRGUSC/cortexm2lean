"""Contracts for waits.c: the function returns 5. `python3 waits.py OUT` writes them, and builds the ELFs with clang and ld.lld. The ELFs for
ARMv7-M are kept here for tests/test_prove.py."""
import json, os, pathlib, subprocess as sp, sys
D = pathlib.Path(__file__).resolve().parent
ROOT = D.parents[2]
# name: bytes of the counter's region, type of n (None: a third region holds the end), whether the contract is true. ARMv6-M faults on a word
# that is not aligned, and a contract can't ask for it, so up_word is true for ARMv7-M only.
CASES = {'up_word': (4, 'u32', True), 'by_two': (1, 'u8', False), 'two_stores': (1, 'u8', False), 'moving_end': (1, None, False)}
TARGET = {'armv6m': 'thumbv6m-none-eabi', 'armv7m': 'thumbv7m-none-eabi'}


def write(out, name):
    size, ty, _ = CASES[name]
    zeros = ', '.join(['0'] * size)
    region = {'kind': 'region', 'mode': 'inout'}
    (out / f'{name}.json').write_text(json.dumps({'params': [region, region, {'kind': ty} if ty else region], 'returns': 'u32'}))
    shape, more, witness = ('| [n], [t, done]', '0 < n.toNat', f'[2], [[{zeros}], [0]]') if ty else ('| [], [t, done, e]', 'e.length == 1', f'[], [[{zeros}], [0], [1]]')
    (out / f'{name}.lean').write_text(f"""import CC2Lean
open CC2Lean
namespace {name}
def pre (i : In) : Bool := match i.scalars, i.regions with
  {shape} => t == [{zeros}] && done == [0] && {more}
  | _, _ => false
def post (_ : In) (o : Out) : Bool := o.ret.toNat == 5
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨{witness}⟩, by decide⟩
end {name}
""")


def build(out, name, profile):
    o = out / f'{name}-{profile}.o'
    sp.run([os.environ.get('CLANG', 'clang'), '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', f'--target={TARGET[profile]}',
            '-c', D / 'waits.c', '-o', o], check=True)
    sp.run([os.environ.get('LLD', 'ld.lld'), '-static', '--gc-sections', '--build-id=none', '-T', ROOT / 'bench/image.ld', '-e', name, '-u', name,
            o, '-o', out / f'{name}-{profile}.elf'], check=True)


if __name__ == '__main__':
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for n in CASES:
        write(out, n)
        for p in TARGET:
            build(out, n, p)

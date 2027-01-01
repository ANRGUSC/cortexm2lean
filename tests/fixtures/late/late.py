"""Contracts and ELFs for the late run and its conditions (docs/proofs.md, step 14): late.py OUT writes both with clang and ld.lld. The ELFs are kept here.

lift_trip, soup_pot and ctl_mushroom were written by an agent that had seen neither the benchmark functions nor this prover's rules, from a description of
shapes in words; the C is unchanged, and the contracts are translated from its text. paint.c was written for the order of the attempts."""
import json, os, pathlib, subprocess as sp, sys
D = pathlib.Path(__file__).resolve().parent
ROOT = D.parents[2]
TARGET = {'armv6m': ('thumbv6m-none-eabi', 'cortex-m0plus'), 'armv7m': ('thumbv7m-none-eabi', 'cortex-m7')}
R, W = {'kind': 'region', 'mode': 'inout'}, {'kind': 'u32'}
IN = {'kind': 'region', 'mode': 'in'}
FIRST = '''def first (p : BitVec 8 → Bool) : List (BitVec 8) → Nat
  | [] => 0
  | x :: xs => if p x then 0 else 1 + first p xs
'''
PAINT = ('paint.c', [R, W], 'void', '', '| [n], [plank] => n.toNat ≤ 20 && plank.length == n.toNat', "| _, [plank], [plank'] => plank' == plank.map (· ^^^ SHADE)", '[1], [[5]]')
# name: (source, parameters, returns, definitions, precondition, postcondition, an allowed input)
C = {
    'lift_trip': ('lift_trip.c', [W, W, R], 'u32', '', '| [order, _], [log] => order.toNat ≤ 207 && 29 ≤ log.length && log.length ≤ 38',
        """| [order, start], [log], [log'] =>
      let stops := order.toNat / 8
      let l := splice log 0 ((List.range stops).map fun i => BitVec.ofNat 8 (start.toNat + i))
      if order.toNat % 8 = 0 then o.ret.toNat == stops && log' == splice l 26 [BitVec.ofNat 8 (start.toNat + stops)]
      else if order.toNat % 8 = 1 then o.ret.toNat == 2 * stops + 3 && log' == splice l 27 [1]
      else if order.toNat % 8 = 2 then o.ret.toNat == 0 && log' == splice l 28 [BitVec.ofNat 8 stops]
      else o.ret.toNat == 2 ^ 32 - 1 && log' == l""", '[0, 0], [List.replicate 29 0]'),
    'soup_pot': ('soup_pot.c', [W, W, IN, R], 'u32', '', '| [order, _], [broth, bowl] => order.toNat ≤ 115 && 34 ≤ broth.length && broth.length ≤ 43 && 34 ≤ bowl.length && bowl.length ≤ 43',
        """| [order, taste], [broth, bowl], [_, bowl'] =>
      let t := taste.toNat
      let pinch : BitVec 8 := if t = 0 then 6 else if t < 25 then 71 else if t < 200 then 158 else 229
      bowl' == splice bowl 0 ((broth.take (order.toNat / 4)).map (· + pinch)) &&
        o.ret.toNat == if order.toNat % 4 = 0 then 18 else if order.toNat % 4 = 1 then 244 else if order.toNat % 4 = 2 then 103 else 57""",
        '[0, 0], [List.replicate 34 0, List.replicate 34 0]'),
    'ctl_mushroom': ('ctl_mushroom.c', [IN, W, W, W], 'u32', FIRST, '| [_, _, _], [width] => width.length == 16',
        """| [least, rain, moon], [width], _ =>
      let i := first (fun x => decide (x.toNat > least.toNat)) width
      o.ret.toNat == (if rain.toNat < 6 then 37 else 211) + if i < 16 then i + (if moon.toNat ≥ 15 then 90 else 13) else 0""", '[0, 0, 0], [List.replicate 16 0]'),
    'paint_planks': (*PAINT[:5], PAINT[5].replace('SHADE', '0x2c'), PAINT[6]),
    'sand_planks': (*PAINT[:5], PAINT[5].replace('SHADE', '0x11'), PAINT[6])}


def write(out, name):
    _, ps, ret, defs, pre, post, wit = C[name]
    (out / f'{name}.json').write_text(json.dumps({'params': ps, 'returns': ret}))
    (out / f'{name}.lean').write_text(f"""import CC2Lean
open CC2Lean
namespace {name}
{defs}def pre (i : In) : Bool := match i.scalars, i.regions with
  {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  {post}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨{wit}⟩, by decide⟩
end {name}
""")


def build(out, name, profile):
    src, (target, cpu) = C[name][0], TARGET[profile]
    o = out / f'{name}-{profile}.o'
    sp.run([os.environ.get('CLANG', 'clang'), '-std=c99', '-O2' if src == 'lift_trip.c' else '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections',
            f'--target={target}', f'-mcpu={cpu}', '-c', D / src, '-o', o], check=True)
    sp.run([os.environ.get('LLD', 'ld.lld'), '-static', '--gc-sections', '--build-id=none', '-T', ROOT / 'bench/image.ld', '-e', name, '-u', name,
            o, '-o', out / f'{name}-{profile}.elf'], check=True)
    o.unlink()


if __name__ == '__main__':
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for n in C:
        write(out, n)
        for p in TARGET:
            build(out, n, p)

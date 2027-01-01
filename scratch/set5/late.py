"""Contracts for the functions in src, translated from notes/examples/late5/README.md. late.py OUT writes contracts and ELFs."""
import json, os, pathlib, subprocess as sp, sys
D = pathlib.Path(__file__).resolve().parent
ROOT = D.parents[1]
TARGET = {'armv6m': 'thumbv6m-none-eabi', 'armv7m': 'thumbv7m-none-eabi'}
I, O, W = {'kind': 'region', 'mode': 'in'}, {'kind': 'region', 'mode': 'inout'}, {'kind': 'u32'}
# name: (source, parameters, returns, definitions, pre arm, post arm, witness)
M = 'def marks (n : Nat) (f : Nat → Nat) : List (BitVec 8) := (List.range n).map fun i => BitVec.ofNat 8 (f i)\n'
# an array of at least the stated size
AL = lambda l, n: f"{n} ≤ {l}.length && {l}.length ≤ {n + 9}"
C = {
 'jam_shelf': ('jam_shelf', [W, W, I, O], 'u32', '', f'| [crate, _], [plain, label] => crate.toNat ≤ 99 && {AL("plain", 30)} && {AL("label", 30)}',
   """| [crate, season], [plain, label], [_, label'] =>
      let jars := crate.toNat / 4
      let ink : BitVec 8 := if season.toNat < 4 then 53 else if season.toNat < 19 then 198 else 91
      label' == splice label 0 ((plain.take jars).map (· ^^^ ink)) &&
        o.ret.toNat == if crate.toNat % 4 = 0 then 212 else if crate.toNat % 4 = 1 then 47 else if crate.toNat % 4 = 2 then 139 else 6""", '[0, 0], [List.replicate 30 0, List.replicate 30 0]'),
 'tram_bell': ('tram_bell', [W, W, I, O], 'u32', '', f'| [ride, _], [tone, bell] => ride.toNat ≤ 175 && {AL("tone", 27)} && {AL("bell", 27)}',
   """| [ride, zone], [tone, bell], [_, bell'] =>
      let z := zone.toNat
      let lift : BitVec 8 := if z = 0 then 9 else if z < 7 then 52 else if z < 60 then 117 else 203
      let fare := if z = 0 then 130 else if z < 7 then 175 else if z < 60 then 31 else 248
      let kind := ride.toNat % 8
      bell' == splice bell 0 ((tone.take (ride.toNat / 8)).map (· + lift)) &&
        o.ret.toNat == fare + if kind = 0 then 14 else if kind < 5 then 83 else if kind = 5 then 201 else 2""", '[0, 0], [List.replicate 27 0, List.replicate 27 0]'),
 'kite_tail': ('kite_tail', [W, W, W, O], 'u32', M, f'| [bows, _, _], [tail] => bows.toNat ≤ 23 && {AL("tail", 28)}',
   """| [bows, wind, reel], [tail], [tail'] =>
      let dye : BitVec 32 := if wind.toNat < 12 then 29 else if wind.toNat < 45 then 162 else 116
      tail' == splice tail 0 (marks bows.toNat fun i => (BitVec.ofNat 32 (reel.toNat + 3 * i) ^^^ dye).toNat) &&
        o.ret.toNat == if reel.toNat % 8 = 0 then 94 else if reel.toNat % 8 = 5 then FIVE else 161""", '[0, 0, 0], [List.replicate 28 0]'),
 'soup_pot': ('soup_pot', [W, W, I, O], 'u32', '', f'| [order, _], [broth, bowl] => order.toNat ≤ 115 && {AL("broth", 34)} && {AL("bowl", 34)}',
   """| [order, taste], [broth, bowl], [_, bowl'] =>
      let t := taste.toNat
      let pinch : BitVec 8 := if t = 0 then 6 else if t < 25 then 71 else if t < 200 then 158 else 229
      bowl' == splice bowl 0 ((broth.take (order.toNat / 4)).map (· + pinch)) &&
        o.ret.toNat == if order.toNat % 4 = 0 then 18 else if order.toNat % 4 = 1 then 244 else if order.toNat % 4 = 2 then 103 else 57""", '[0, 0], [List.replicate 34 0, List.replicate 34 0]'),
 'sled_run': ('sled_run', [W, W, I, O], 'u32', '', f'| [pass, _], [flag, gate] => pass.toNat / 256 % 256 ≤ 26 && {AL("flag", 32)} && {AL("gate", 32)}',
   """| [pass, frost], [flag, gate], [_, gate'] =>
      let f := frost.toNat
      let sled := pass.toNat % 256
      let paint : BitVec 8 := if f < 3 then 225 else if f < 31 then 76 else 151
      let wax := if f < 3 then 150 else if f < 31 then 29 else 242
      gate' == splice gate 0 ((flag.take (pass.toNat / 256 % 256)).map (· ^^^ paint)) &&
        o.ret.toNat == wax + if sled < 40 then 11 else if sled = 200 then 185 else 76""", '[0, 0], [List.replicate 32 0, List.replicate 32 0]'),
 'bead_cord': ('bead_cord', [W, W, W, O], 'u32', M, f'| [cord, _, _], [bead] => cord.toNat ≤ 91 && {AL("bead", 29)}',
   """| [cord, oven, tint], [bead], [bead'] =>
      let glaze : BitVec 32 := if oven.toNat < 90 then 46 else if oven.toNat < 160 then 211 else 104
      let knot := cord.toNat % 4
      bead' == splice bead 0 (marks (cord.toNat / 4) fun i => (BitVec.ofNat 32 (tint.toNat + i) ^^^ glaze).toNat + knot) &&
        o.ret.toNat == if knot = 0 then 191 else if knot = 2 then 250 else 22""", '[0, 0, 0], [List.replicate 29 0]'),
 'ctl_mushroom': ('ctl_mushroom', [I, W, W, W], 'u32', 'def first (p : BitVec 8 → Bool) : List (BitVec 8) → Nat\n  | [] => 0\n  | x :: xs => if p x then 0 else 1 + first p xs\n', '| [_, _, _], [width] => width.length == 16',
   """| [least, rain, moon], [width], _ =>
      let i := first (fun x => decide (x.toNat > least.toNat)) width
      o.ret.toNat == (if rain.toNat < 6 then 37 else 211) + if i < 16 then i + (if moon.toNat ≥ 15 then 90 else 13) else 0""", '[0, 0, 0], [List.replicate 16 0]'),
 'ctl_postbox': ('ctl_postbox', [I, W, W, W], 'u32', 'def first (p : BitVec 8 → Bool) : List (BitVec 8) → Nat\n  | [] => 0\n  | x :: xs => if p x then 0 else 1 + first p xs\n', '| [_, _, _], [hole] => hole.length == 16',
   """| [stamp, minute, parcel], [hole], _ =>
      let i := first (fun x => decide (x.toNat = stamp.toNat)) hole
      o.ret.toNat == if minute.toNat ≥ 1000 then (if parcel.toNat = 0 then 61 else 147)
        else (if minute.toNat < 30 then 23 else 171) + ((if parcel.toNat = 0 then 5 else 88) ^^^ i)""", '[0, 0, 0], [List.replicate 16 0]')}
def vary(name, a, b):
    c = C[name]; assert a in c[5]; C[name] = (*c[:5], c[5].replace(a, b), c[6])
C['kite_tail_wrong'] = C['kite_tail']; vary('kite_tail_wrong', 'FIVE', '161'); vary('kite_tail', 'FIVE', '223')
C['jam_shelf_wrong'] = C['jam_shelf']
vary('jam_shelf_wrong', "label' == splice label 0 ((plain.take jars).map (· ^^^ ink))",
     "label' == (let l := splice label 0 ((plain.take jars).map (· ^^^ ink)); if jars = 0 then l else splice l (jars - 1) [(plain.getD (jars - 1) 0 ^^^ ink) + 1])")


def write(out, name):
    src, ps, ret, defs, pre, post, wit = C[name]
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


def build(out, name, p):
    src = C[name][0]
    o = out / f'{src}-{p}.o'
    sp.run([os.environ.get('CLANG', 'clang'), '-std=c99', '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', f'--target={TARGET[p]}', '-mcpu=' + {'armv6m': 'cortex-m0plus', 'armv7m': 'cortex-m7'}[p], '-c', D / f'src/{src}.c', '-o', o], check=True)
    sp.run([os.environ.get('LLD', 'ld.lld'), '-static', '--gc-sections', '--build-id=none', '-T', ROOT / 'bench/image.ld', '-e', src, '-u', src, o, '-o', out / f'{name}-{p}.elf'], check=True)


if __name__ == '__main__':
    out = pathlib.Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
    for n in C:
        write(out, n)
        for p in TARGET:
            build(out, n, p)

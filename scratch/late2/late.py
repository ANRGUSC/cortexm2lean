"""Contracts for the functions in src, translated from notes/examples/late2/README.md. late.py OUT writes contracts and ELFs."""
import json, os, pathlib, subprocess as sp, sys
D = pathlib.Path(__file__).resolve().parent
ROOT = next(p for p in D.parents if (p / 'bench/image.ld').exists())
TARGET = {'armv6m': 'thumbv6m-none-eabi', 'armv7m': 'thumbv7m-none-eabi'}
I, O, W = {'kind': 'region', 'mode': 'in'}, {'kind': 'region', 'mode': 'inout'}, {'kind': 'u32'}
# name: (source, parameters, returns, definitions, pre arm, post arm, witness)
C = {
 'hive_round': ('hive_round', [W, O, I, O], 'u32', 'def sum (l : List (BitVec 8)) : Nat := (l.map (·.toNat)).foldl (· + ·) 0\n',
   '| [label], [slip, comb, tray] => label.toNat ≤ 123 && slip.length == 7 && comb.length == 30 && tray.length == 30',
   """| [label], [slip, comb, tray], [slip', _, tray'] =>
      let frames := label.toNat / 4
      let honey := sum (comb.take frames)
      let s0 := slip.set 0 (label.setWidth 8)
      tray' == (comb.take frames).map (· ^^^ 85) ++ tray.drop frames &&
      (if label.toNat % 4 = 0 then o.ret.toNat == honey && slip' == ((s0.set 1 (BitVec.ofNat 8 honey)).set 4 (BitVec.ofNat 8 (honey + frames))).set 6 (BitVec.ofNat 8 (5 * honey))
      else if label.toNat % 4 = ONE then o.ret.toNat == honey + 2 * frames && slip' == s0.set 2 (BitVec.ofNat 8 frames)
      else if label.toNat % 4 = TWO then o.ret.toNat == 3 * honey && slip' == s0.set 3 7
      else o.ret.toNat == 500 && slip' == s0)""", '[0], [List.replicate 7 0, List.replicate 30 0, List.replicate 30 0]'),
 'lift_trip': ('lift_trip', [W, W, O], 'u32', '', '| [order, _], [log] => order.toNat ≤ 207 && log.length == 29',
   """| [order, start], [log], [log'] =>
      let stops := order.toNat / 8
      let l := (List.range stops).map (fun i => BitVec.ofNat 8 (start.toNat + i)) ++ log.drop stops
      if order.toNat % 8 = 0 then o.ret.toNat == stops && log' == l.set 26 (BitVec.ofNat 8 (start.toNat + stops))
      else if order.toNat % 8 = 1 then o.ret.toNat == 2 * stops + 3 && log' == l.set 27 1
      else if order.toNat % 8 = 2 then o.ret.toNat == 0 && log' == l.set 28 (BitVec.ofNat 8 stops)
      else o.ret.toNat == 2 ^ 32 - 1 && log' == l""", '[0, 0], [List.replicate 29 0]'),
 'water_plan': ('water_plan', [W, W, O, O], 'u32', '', '| [_, n], [opens, shuts] => n.toNat ≤ 30 && opens.length == 31 && shuts.length == 31',
   """| [source, n], [opens, shuts], [opens', shuts'] =>
      let s := source.toNat
      let first := if s < 10 then 3 * s else if s < 100 then s else 240
      let step := if s < 10 then 2 else if s < 100 then 5 else 7
      let a := (List.range n.toNat).map (fun i => BitVec.ofNat 8 (first + step * INDEX)) ++ opens.drop n.toNat
      let b := (List.range n.toNat).map (fun i => BitVec.ofNat 8 (first + step * i + 6)) ++ shuts.drop n.toNat
      o.ret.toNat == step * n.toNat && opens' == (if s < 10 then a.set 30 (source.setWidth 8) else a) &&
        shuts' == if 10 ≤ s ∧ s < 100 then b.set 30 (BitVec.ofNat 8 (s - 10)) else b""", '[0, 0], [List.replicate 31 0, List.replicate 31 0]'),
 'knit_row': ('knit_row', [W, W, W, O], 'u32', '', '| [_, _, n], [row] => n.toNat ≤ 40 && row.length == 83',
   """| [edge, yarn, n], [row], [row'] =>
      let y : BitVec 32 := yarn.setWidth 32
      let base := if edge.toNat = 0 then y else if edge.toNat = 1 then y + 15 else y >>> 1
      let twist := if edge.toNat = 0 then 0 else if edge.toNat = 1 then 1 else 4
      let stitch := fun i => BitVec.ofNat 8 ((base ^^^ BitVec.ofNat 32 i).toNat + twist)
      let r := (List.range n.toNat).map stitch ++ (List.range n.toNat).map (fun i => stitch (n.toNat - 1 - i)) ++ row.drop (2 * n.toNat)
      o.ret.toNat == 2 * n.toNat + twist &&
        row' == if edge.toNat = 0 then r else if edge.toNat = 1 then r.set 80 (yarn.setWidth 8) else r.set 82 (edge.setWidth 8)""", '[0, 0, 0], [List.replicate 83 0]'),
 'ctl_parcel': ('ctl_parcel', [I, W, W], 'u32', 'def least (limit : Nat) : List (BitVec 8) → Nat → Nat\n  | [], _ => 0\n  | w :: ws, t => if t + w.toNat > limit then 0 else 1 + least limit ws (t + w.toNat)\n',
   '| [n, _], [weight] => n.toNat ≤ 30 && weight.length == 30', '| [n, limit], [weight], _ => o.ret.toNat == least limit.toNat (weight.take n.toNat) 0', '[0, 0], [List.replicate 30 0]'),
 'ctl_chess': ('ctl_chess', [I, W, W, O], 'u32', 'def sum (l : List (BitVec 8)) : Nat := (l.map (·.toNat)).foldl (· + ·) 0\n', '| [n, _], [used, dial] => n.toNat ≤ 32 && used.length == 32 && dial.length == 6',
   """| [n, black], [used, dial], [_, dial'] =>
      let spent := sum (used.take n.toNat)
      if black.toNat = 0 then o.ret.toNat == spent && dial' == ((dial.set 0 (n.setWidth 8)).set 2 (BitVec.ofNat 8 (3 * spent))).set 4 1
      else o.ret.toNat == spent + 5 && dial' == ((dial.set 1 (BitVec.ofNat 8 spent)).set 3 (BitVec.ofNat 8 (n.toNat + 9))).set 5 (black.setWidth 8)""", '[0, 0], [List.replicate 32 0, List.replicate 6 0]'),
 'ctl_bus': ('ctl_bus', [W, W, W, O], 'u32', '', '| [_, _, n], [dep] => n.toNat ≤ 13 && dep.length == 20',
   """| [day, shift, n], [dep], [dep'] =>
      let d := (dep.take n.toNat).map (· + shift.setWidth 8) ++ dep.drop n.toNat
      let k := day.toNat
      if k ≤ 4 then o.ret.toNat == n.toNat && dep' == d.set 13 (day.setWidth 8)
      else if k = 5 then o.ret.toNat == 2 * n.toNat && dep' == ((d.set 14 (shift.setWidth 8)).set 17 (BitVec.ofNat 8 (n.toNat + 3))).set 19 (BitVec.ofNat 8 (5 * shift.toNat))
      else if k = 6 then o.ret.toNat == shift.toNat && dep' == d.set 15 (n.setWidth 8)
      else if k = 7 then o.ret.toNat == 0 && dep' == d.set 16 1
      else o.ret.toNat == 2 ^ 32 - 1 && dep' == d""", '[0, 0, 0], [List.replicate 20 0]')}
def vary(name, a, b):
    c = C[name]; C[name] = (*c[:5], c[5].replace(a, b), c[6])
for new, old, swaps in (('hive_round_wrong', 'hive_round', (('ONE', '2'), ('TWO', '1'))), ('water_plan_wrong', 'water_plan', (('INDEX', '(i + 1)'),))):
    C[new] = C[old]
    for a, b in swaps: vary(new, a, b)
vary('hive_round', 'ONE', '1'); vary('hive_round', 'TWO', '2'); vary('water_plan', 'INDEX', 'i')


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
    sp.run([os.environ.get('CLANG', 'clang'), '-std=c99', '-O2', '-ffreestanding', '-fno-builtin', '-ffunction-sections', f'--target={TARGET[p]}', '-c', D / f'src/{src}.c', '-o', o], check=True)
    sp.run([os.environ.get('LLD', 'ld.lld'), '-static', '--gc-sections', '--build-id=none', '-T', ROOT / 'bench/image.ld', '-e', src, '-u', src, o, '-o', out / f'{name}-{p}.elf'], check=True)


if __name__ == '__main__':
    out = pathlib.Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
    for n in C:
        write(out, n)
        for p in TARGET:
            build(out, n, p)

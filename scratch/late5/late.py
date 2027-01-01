"""Contracts for the functions in src, translated from notes/examples/late2/README.md. late.py OUT writes contracts and ELFs."""
import json, os, pathlib, subprocess as sp, sys
D = pathlib.Path(__file__).resolve().parent
ROOT = D.parents[1]
TARGET = {'armv6m': 'thumbv6m-none-eabi', 'armv7m': 'thumbv7m-none-eabi'}
I, O, W = {'kind': 'region', 'mode': 'in'}, {'kind': 'region', 'mode': 'inout'}, {'kind': 'u32'}
# name: (source, parameters, returns, definitions, pre arm, post arm, witness)
M = 'def marks (n : Nat) (f : Nat → Nat) : List (BitVec 8) := (List.range n).map fun i => BitVec.ofNat 8 (f i)\n'
AL = lambda l, n: f"{n} ≤ {l}.length && {l}.length ≤ {n + 9}"
C = {
 'water_plan': ('water_plan', [W, W, O, O], 'u32', M, f'| [_, n], [opens, shuts] => n.toNat ≤ 30 && {AL("opens", 31)} && {AL("shuts", 31)}',
   """| [source, n], [opens, shuts], [opens', shuts'] =>
      let s := source.toNat
      let first := if s < 10 then 3 * s else if s < 100 then s else 240
      let step := if s < 10 then 2 else if s < 100 then 5 else 7
      let a := splice opens 0 (marks n.toNat fun i => first + step * INDEX)
      let b := splice shuts 0 (marks n.toNat fun i => first + step * i + 6)
      o.ret.toNat == step * n.toNat && opens' == (if s < 10 then splice a 30 [source.setWidth 8] else a) &&
        shuts' == if 10 ≤ s ∧ s < 100 then splice b 30 [BitVec.ofNat 8 (s - 10)] else b""", '[0, 0], [List.replicate 31 0, List.replicate 31 0]'),
 'lift_trip': ('lift_trip', [W, W, O], 'u32', M, f'| [order, _], [log] => order.toNat ≤ 207 && {AL("log", 29)}',
   """| [order, start], [log], [log'] =>
      let stops := order.toNat / 8
      let l := splice log 0 (marks stops fun i => start.toNat + i)
      if order.toNat % 8 = 0 then o.ret.toNat == stops && log' == splice l 26 [BitVec.ofNat 8 (start.toNat + stops)]
      else if order.toNat % 8 = 1 then o.ret.toNat == 2 * stops + 3 && log' == splice l 27 [1]
      else if order.toNat % 8 = 2 then o.ret.toNat == 0 && log' == splice l 28 [BitVec.ofNat 8 stops]
      else o.ret.toNat == 2 ^ 32 - 1 && log' == l""", '[0, 0], [List.replicate 29 0]'),
 'knit_row': ('knit_row', [W, W, W, O], 'u32', M, f'| [_, _, n], [row] => n.toNat ≤ 40 && {AL("row", 83)}',
   """| [edge, yarn, n], [row], [row'] =>
      let y : BitVec 32 := yarn.setWidth 32
      let base := if edge.toNat = 0 then y else if edge.toNat = 1 then y + 15 else y >>> 1
      let twist := if edge.toNat = 0 then 0 else if edge.toNat = 1 then 1 else 4
      let stitch := fun i => (base ^^^ BitVec.ofNat 32 i).toNat + twist
      let r := splice row 0 (marks n.toNat stitch ++ marks n.toNat fun i => stitch (n.toNat - 1 - i))
      o.ret.toNat == 2 * n.toNat + twist &&
        row' == if edge.toNat = 0 then r else if edge.toNat = 1 then splice r 80 [yarn.setWidth 8] else splice r 82 [edge.setWidth 8]""", '[0, 0, 0], [List.replicate 83 0]')}
def vary(name, a, b):
    c = C[name]; C[name] = (*c[:5], c[5].replace(a, b), c[6])
C['water_plan_wrong'] = C['water_plan']; vary('water_plan_wrong', 'INDEX', '(i + 1)'); vary('water_plan', 'INDEX', 'i')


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

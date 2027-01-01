"""Contracts for the functions in src, translated from notes/examples/late2/README.md. late.py OUT writes contracts and ELFs."""
import json, os, pathlib, subprocess as sp, sys
D = pathlib.Path(__file__).resolve().parent
ROOT = next(p for p in D.parents if (p / 'bench/image.ld').exists())
TARGET = {'armv6m': 'thumbv6m-none-eabi', 'armv7m': 'thumbv7m-none-eabi'}
I, O, W = {'kind': 'region', 'mode': 'in'}, {'kind': 'region', 'mode': 'inout'}, {'kind': 'u32'}
# name: (source, parameters, returns, definitions, pre arm, post arm, witness)
FIRST = """def first (p : BitVec 8 → Bool) : List (BitVec 8) → Nat
  | [] => 0
  | x :: xs => if p x then 0 else 1 + first p xs
"""
C = {
 'lift_trip': ('lift_trip', [I, W, W, O], 'u32', '', '| [stops, _], [floors, log] => stops.toNat ≤ 31 && floors.length == stops.toNat && 40 ≤ log.length && log.length ≤ 60',
   """| [stops, hour], [floors, log], [floors', log'] =>
      let key : BitVec 8 := if hour.toNat < 6 then 1 else if hour.toNat < 9 then 2 else if hour.toNat < 17 then 4 else if hour.toNat < 20 then 8 else 16
      o.ret.toNat == stops.toNat && floors' == floors &&
      log' == splice log 0 (BitVec.ofNat 8 (8 * stops.toNat) :: floors.map (· ^^^ key))""", '[0, 0], [[], List.replicate 40 0]'),
 'water_plan': ('water_plan', [I, W, W, O], 'u32', '', '| [n, _], [valve, sheet] => n.toNat ≤ 30 && valve.length == n.toNat && sheet.length == 64',
   """| [_, source], [valve, sheet], [valve', sheet'] =>
      let mark : BitVec 8 := if source.toNat < 10 then 1 else if source.toNat < 100 then 2 else 4
      o.ret.toNat == mark.toNat && valve' == valve && sheet' == splice (splice sheet 0 valve) PLACE (valve.map (· ^^^ mark))""", '[0, 0], [[], List.replicate 64 0]'),
 'first_low': ('first_low', [I, W, W], 'u32', FIRST, '| [_, _], [reading] => reading.length == 32', '| [limit, off], [reading], _ => o.ret.toNat == (if off.toNat = 0 then 0 else 100) + first (fun x => x.toNat < limit.toNat) reading', '[0, 0], [List.replicate 32 0]')}
def vary(name, a, b):
    c = C[name]; C[name] = (*c[:5], c[5].replace(a, b), c[6])
C['water_plan_wrong'] = C['water_plan']; vary('water_plan_wrong', 'PLACE', '31'); vary('water_plan', 'PLACE', '32')
C['lift_trip_wrong'] = C['lift_trip']; vary('lift_trip_wrong', '8 * stops', '8 * stops.toNat + 1 + 0 * stops')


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
    sp.run([os.environ.get('CLANG', 'clang'), '-std=c99', '-O2', '-ffreestanding', '-fno-builtin', '-ffunction-sections', f'--target={TARGET[p]}', '-c', D / 'marks.c', '-o', o], check=True)
    sp.run([os.environ.get('LLD', 'ld.lld'), '-static', '--gc-sections', '--build-id=none', '-T', ROOT / 'bench/image.ld', '-e', src, '-u', src, o, '-o', out / f'{name}-{p}.elf'], check=True)


if __name__ == '__main__':
    out = pathlib.Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
    for n in C:
        write(out, n)
        for p in TARGET:
            build(out, n, p)

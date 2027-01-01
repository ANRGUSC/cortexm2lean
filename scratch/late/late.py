"""Contracts for the functions in src, translated from notes/examples/late/README.md. late.py OUT writes contracts and ELFs."""
import json, os, pathlib, subprocess as sp, sys
D = pathlib.Path(__file__).resolve().parent
ROOT = next(p for p in D.parents if (p / 'bench/image.ld').exists())
TARGET = {'armv6m': 'thumbv6m-none-eabi', 'armv7m': 'thumbv7m-none-eabi'}
I, O, W = {'kind': 'region', 'mode': 'in'}, {'kind': 'region', 'mode': 'inout'}, {'kind': 'u32'}
U16 = 'def half (l : List (BitVec 8)) (k : Nat) : Nat := le (slice l (2 * k) 2)\n'
# name: (source, parameters, returns, definitions, pre arm, post arm, witness)
C = {
 'signal_wait': ('signal_wait', [W, W], 'u32', '', '| [junction, sec], [] => junction.toNat % 4 == 0 && sec.toNat ≤ 47',
   '| [junction, sec], [], _ => o.ret.toNat == (junction.toNat / 4 + 5 * sec.toNat) % 2 ^ 32', '[8, 3], []'),
 'tide_gauge': ('tide_gauge', [W, W], 'u32', '', '| [log, hour], [] => log.toNat % 8 == 0 && hour.toNat ≤ 31',
   '| [log, hour], [], _ => o.ret.toNat == if log.toNat / 2 ^ hour.toNat % 2 = 1 then hour.toNat + 1 else 0', '[8, 3], []'),
 'dial_eighth': ('dial_eighth', [W] * 6, 'u32', '', '| [clicks, _, _, _, _, _], [] => clicks.toNat ≤ 5000',
   '''| [clicks, power, gain, range, probe, warm], [], _ =>
      let fault := if power.toNat < 9 then 1 else if gain.toNat > 20 then 2 else if range.toNat = 3 then 3 else if probe.toNat ≥ 100 then 4 else if warm.toNat = 0 then 5 else 0
      o.ret.toNat % 8 == clicks.toNat % 8 && o.ret.toNat / 8 == fault''', '[5, 9, 1, 1, 1, 1], []'),
 'board_turn': ('board_turn', [W] * 6, 'u32', '', '| [moves, _, _, _, _, _], [] => moves.toNat ≤ 500',
   '''| [moves, pawns, die, cards, coins, rank], [], _ =>
      let bonus := (if pawns.toNat > 4 then 2 else 0) + (if die.toNat = 6 then 4 else 0) + (if cards.toNat < 3 then 6 else 0) + (if coins.toNat ≥ 10 then 8 else 0) + (if rank.toNat ≠ 0 then 10 else 0)
      o.ret.toNat % 2 == moves.toNat % 2 && o.ret.toNat == moves.toNat + bonus''', '[5, 9, 1, 1, 1, 1], []'),
 'ticket_record': ('ticket_record', [O, W, W, W, W], 'u32', '', '| [len, _, fare, zone], [rec] => 20 ≤ len.toNat && len.toNat ≤ 64 && rec.length == len.toNat && fare.toNat < 65536 && zone.toNat < 65536',
   '''| [_, serial, fare, zone], [rec], [rec'] => o.ret.toNat == 20 &&
      rec' == (bytes 4 serial.toNat).reverse ++ (bytes 2 FARE) ++ (bytes 2 zone.toNat).reverse ++ (List.range 12).map (fun i => BitVec.ofNat 8 (zone.toNat + 7 * i)) ++ rec.drop 20'''.replace('(bytes 2 FARE)', '(bytes 2 fare.toNat).reverse'), '[20, 1, 2, 3], [List.replicate 20 0]'),
 'weather_frame': ('weather_frame', [O, W, W, W, W], 'void', '', '| [len, _, wind, rain], [out] => 8 ≤ len.toNat && len.toNat ≤ 40 && out.length == len.toNat && wind.toNat < 65536 && rain.toNat < 65536',
   '''| [len, pressure, wind, rain], [_], [out'] =>
      out' == bytes 4 pressure.toNat ++ bytes 2 wind.toNat ++ bytes 2 rain.toNat ++ (List.range (len.toNat - 8)).map (fun i => BitVec.ofNat 8 (5 * (i + 8) + 1))''', '[8, 1, 2, 3], [List.replicate 8 0]'),
 'recipe_left': ('recipe_left', [I, O, W], 'u32', U16 + 'def sum (l : List (BitVec 8)) (a b : Nat) : Nat := ((List.range b).drop a).foldl (fun s k => s + half l k) 0\n',
   '| [n], [grams, left] => n.toNat ≤ 40 && grams.length == 2 * n.toNat && left.length == 4 * n.toNat',
   '''| [n], [grams, _], [_, left'] => o.ret.toNat == sum grams 0 n.toNat && left' == (List.range n.toNat).flatMap fun i => bytes 4 (sum grams (i + 1) n.toNat)''', '[1], [[5, 0], [0, 0, 0, 0]]'),
 'climb_gap': ('climb_gap', [I, W], 'u32', U16 + 'def top (l : List (BitVec 8)) (n : Nat) : Nat := (List.range n).foldl (fun m k => max m (half l k)) 0\n',
   '| [n], [height] => n.toNat ≤ 40 && height.length == 2 * n.toNat',
   '''| [n], [height], _ => o.ret.toNat == (List.range n.toNat).foldl (fun s k => s + (top height n.toNat - half height k)) 0''', '[1], [[5, 0]]'),
 'ctl_parking': ('ctl_parking', [I, W], 'u32', U16 + 'def first (l : List (BitVec 8)) (lim : Nat) : Nat → Nat → Nat\n  | 0, k => k\n  | n + 1, k => if half l k < lim then k else first l lim n (k + 1)\n',
   '| [_], [bay] => bay.length == 118', '| [limit], [bay], _ => o.ret.toNat == first bay limit.toNat 59 0', '[1], [List.replicate 118 0]'),
 'ctl_greenhouse': ('ctl_greenhouse', [W, W, O], 'u32', '''def stage (sw : Nat) (s : Nat × List (BitVec 8)) (m k : Nat) : Nat × List (BitVec 8) :=
  if sw / 2 ^ k % 2 = 1 then let t := (m * s.1 + k + 1) % 2 ^ 32; (t, splice (splice s.2 (8 * k) (bytes 4 s.1)) (8 * k + 4) (bytes 4 t)) else s
def six (sw heat : Nat) (log : List (BitVec 8)) := stage sw (stage sw (stage sw (stage sw (stage sw (stage sw (heat, log) 3 0) 5 1) 7 2) 9 3) 11 4) 13 5
def mixed (t : Nat) : Nat := (List.range 16).foldl (fun t i => ((t ^^^ (t / 8)) + i) % 2 ^ 32) t
''', '| [_, _], [log] => log.length == 48', "| [sw, heat], [log], [log'] => let r := six sw.toNat heat.toNat log; o.ret.toNat == mixed r.1 && log' == r.2", '[1, 2], [List.replicate 48 0]'),
 'ctl_tank': ('ctl_tank', [W, W, W, O], 'u32', 'def days (w use : Nat) : Nat → Nat → Nat\n  | 0, d => d\n  | n + 1, d => if w - d * use < use then d else days w use n (d + 1)\n',
   '| [_, _, _], [log] => log.length == 12', '''| [level, use, rain], [log], [log'] =>
      let w := if rain.toNat = 0 then level.toNat else (level.toNat + 3 * rain.toNat + 1) % 2 ^ 32
      o.ret.toNat == days w use.toNat 34 0 && log' == if rain.toNat = 0 then log else bytes 4 level.toNat ++ bytes 4 w ++ bytes 4 rain.toNat''', '[1, 2, 0], [List.replicate 12 0]')}
c = C['ticket_record']; assert '(bytes 2 fare.toNat).reverse' in c[5]
C['wrong_ticket_order'] = (*c[:5], c[5].replace('(bytes 2 fare.toNat).reverse', 'bytes 2 fare.toNat'), c[6])
c = C['recipe_left']; C['wrong_recipe_index'] = (*c[:5], c[5].replace('(i + 1)', 'i'), c[6])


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
    sp.run([os.environ.get('CLANG', 'clang'), '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', f'--target={TARGET[p]}', '-c', D / f'src/{src}.c', '-o', o], check=True)
    sp.run([os.environ.get('LLD', 'ld.lld'), '-static', '--gc-sections', '--build-id=none', '-T', ROOT / 'bench/image.ld', '-e', src, '-u', src, o, '-o', out / f'{name}-{p}.elf'], check=True)


if __name__ == '__main__':
    out = pathlib.Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
    for n in C:
        write(out, n)
        for p in TARGET:
            build(out, n, p)

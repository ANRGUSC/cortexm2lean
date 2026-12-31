"""Write the contracts of the review's own functions."""
import json, pathlib
D = pathlib.Path(__file__).parent / 'ex'
T = lambda v, z: f'(if {v}.toNat % 8 ≥ 4 then 29 else if {v}.toNat % 8 ≥ 2 then 30 else if {v}.toNat % 8 ≥ 1 then 31 else {z})'
u = {'kind': 'u32'}
P = lambda f, g: f'o.ret.toNat == (if {f} then 1 else 0) + (if {g} then 2 else 0)'
SL = '(if a.toNat / 2 % 64 < 8 then 1 else 0) + (if a.toNat / 128 % 64 < 8 then 2 else 0) + (if a.toNat / 8192 % 64 < 8 then 4 else 0)'
z = 'a.toNat / 2 % 64'
FA = f'64 + (if {z} < 1 then 32 else if {z} < 2 then 31 else if {z} < 4 then 30 else if {z} < 8 then 29 else if {z} < 16 then 28 else if {z} < 32 then 27 else 26)'
C = {
 'fork1': ('a', '', f'o.ret.toNat == if a.toNat % 2 = 1 then {SL} else {FA}'), 'fork2': ('a', '', f'o.ret.toNat == if a.toNat % 2 = 1 then {FA} else {SL}'),
 'many_ok': ('ab', '', P('a.toNat % 64 < 8', 'b.toNat % 64 < 4')), 'many_bad': ('ab', '', P('a.toNat % 64 < 8', 'b.toNat % 64 < 5')),
 'manyw_ok': ('ab', '', P('a.toNat % 64 < 4 ∨ a.toNat % 64 = 5', 'b.toNat % 64 < 4 ∨ b.toNat % 64 = 5')), 'manyw_bad': ('ab', '', P('a.toNat % 64 < 4', 'b.toNat % 64 < 4')),
 'last_bad': ('ab', '', 'o.ret.toNat == 0'),
 'high2_ok': ('a', '', 'o.ret.toNat == if a.toNat < 100 then 9 else 17'),
 'cnt_ok': ('ab', '', f'o.ret.toNat == {T("a", 32)} + {T("b", 32)}'), 'cnt_bad': ('ab', '', f'o.ret.toNat == {T("a", 32)} + {T("b", 31)}'),
 'cntw_ok': ('ab', '', f'o.ret.toNat == {T("a", 31)} + {T("b", 31)}'), 'cntw_bad': ('ab', '', f'o.ret.toNat == {T("a", 32)} + {T("b", 32)}'),
 'keep1_ok': ('ab', '', 'o.ret.toNat == if a.toNat < 9 then b.toNat else 77'), 'keep1_bad': ('ab', '', 'o.ret.toNat == b.toNat'),
 'keep4_ok': ('ab', '', 'o.ret.toNat == if a.toNat < 9 then b.toNat else 77'), 'keep4_bad': ('ab', '', 'o.ret.toNat == b.toNat'),
 'high_ok': ('a', '', 'o.ret.toNat == if a.toNat < 100 then 9 else ((a ^^^ 21) + 6).toNat'), 'high_bad': ('a', '', 'o.ret.toNat == 9'),
 'poke_ok': ('a', 'p', 'o.ret.toNat == 3 && (match o.regions with | [q] => q == [p.getD 0 0, if a.toNat < 50 then p.getD 1 0 else 9, p.getD 2 0, p.getD 3 0] | _ => false)'),
 'poke_bad': ('a', 'p', 'o.ret.toNat == 3 && (match o.regions with | [q] => q == p | _ => false)'),
 'loop3_ok': ('a', '', 'decide (87 ≤ o.ret.toNat) && decide (o.ret.toNat ≤ 96)'), 'loop3_bad': ('a', '', 'decide (87 ≤ o.ret.toNat) && decide (o.ret.toNat ≤ 95)'),
 'loopn_ok': ('ab', '', 'decide (o.ret.toNat ≤ 32)'), 'loopn_bad': ('ab', '', 'decide (o.ret.toNat ≤ 31)'),
}
for n, (sc, rg, post) in C.items():
    pat = f'[{", ".join(sc)}], [{", ".join(rg)}]'
    pre = ' && '.join([f'p.length = 4'] if rg else ['true'])
    ps = [{'kind': 'region', 'mode': 'inout'}] * len(rg) + [u] * len(sc)
    (D / f'{n}.json').write_text(json.dumps({'params': ps, 'returns': 'u32'}) + '\n')
    wit = f'⟨⟨[{", ".join("1" for _ in sc)}], [{"[1, 2, 3, 4]" if rg else ""}]⟩, by decide⟩'
    (D / f'{n}.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {n}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | {pat} => {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | {pat} => {post}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := {wit}
end {n}
''')

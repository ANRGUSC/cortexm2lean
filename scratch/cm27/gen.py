import json, pathlib, sys
D = pathlib.Path(__file__).resolve().parent
R = {'kind': 'region', 'mode': 'inout'}; B = {'kind': 'u8'}; W = {'kind': 'u32'}
ANY = 'o.ret.toNat < 4294967296'
LF = ('[f], [[l]]', '[f], [[l]], [m]', [R, B], '[2], [[9]]')
LFW = (LF[0], LF[1], [R, W], '[9], [[2]]')
TK = ('[k, n], [t]', '[k, n], [t], [u]', [R, W, B], '[1, 9], [[2, 0, 0, 0]]')
CE = ('[], [[c], [e]]', '[], [[c], [e]], [[c1], [e1]]', [R, R], '[], [[5], [5]]')
X = ('[x], []', '[x], [], []', [W], '[512], []')
gt = 'f.toNat < l.toNat'; n3 = '3 * (l.toNat - f.toNat)'; end = 'm == [f.setWidth 8]'
# name: function, shape, pre, post
C = {
 'drain_ok': ('drain', LF, gt, f'o.ret.toNat == {n3} && {end}'),
 'drain_wrap_ok': ('drain', LF, 'true', end),
 'drain_count_ok': ('drain', LF, 'true', f'o.ret.toNat == (if f.toNat < l.toNat then {n3} else 3 * (256 + l.toNat - f.toNat)) && {end}'),
 'drain_equal_bad': ('drain', LF, 'f.toNat ≤ l.toNat', f'o.ret.toNat == {n3} && {end}'),
 'drain_255_bad': ('drain', LF, gt, f'o.ret.toNat == (if l.toNat - f.toNat == 255 then 764 else {n3}) && {end}'),
 'drain_last_bad': ('drain', LF, gt, f'o.ret.toNat == {n3} && m == [f.setWidth 8 + 1]'),
 'step2_bad': ('drain2', LF, gt, ANY),
 'step2_even_ok': ('drain2', LF, f'{gt} && l.toNat % 2 == 0 && f.toNat % 2 == 0', ANY),
 'top_ok': ('drain_top', LF, 'f.toNat ≤ l.toNat', f'o.ret.toNat == {n3} && {end}'),
 'top_zero_bad': ('drain_top', LF, 'f.toNat ≤ l.toNat', f'o.ret.toNat == (if l.toNat == f.toNat then 1 else {n3}) && {end}'),
 'wide_ok': ('wide', LFW, 'l.toNat < f.toNat && f.toNat < 256', f'o.ret.toNat == 3 * (f.toNat - l.toNat) && {end}'),
 'wide_bad': ('wide', LFW, 'l.toNat < f.toNat && f.toNat < 1000', ANY),
 'over_bad': ('over', X, 'true', 'o.ret.toNat % 256 == x.toNat / 256 % 256'),
 'alias_ok': ('alias', TK, 't.length == 4 && 0 < k.toNat && k.toNat < 4 && (t.getD 0 0).toNat < n.toNat', 'u.getD 0 0 == n.setWidth 8'),
 'alias_bad': ('alias', TK, 't.length == 4 && k.toNat < 4 && (t.getD 0 0).toNat < n.toNat', ANY),
 'alias_reg_bad': ('alias', TK, 't.length == 4 && k.toNat == 0 && (t.getD 0 0).toNat < n.toNat', ANY),
 'pace_bad': ('pace', CE, 'c.toNat ≤ e.toNat', ANY),
 'chase_ok': ('chase', CE, 'true', 'c1 == e1'),
 'chase_bad': ('chase', CE, 'true', 'c1 == e1 && e1 == e'),
 'flipback_bad': ('flipback', LF, 'f.toNat != l.toNat', ANY),
}
UP = (LF[0], LF[1], [R, B], '[9], [[2]]')
lt = 'l.toNat < f.toNat'; u3 = '3 * (f.toNat - l.toNat)'
C2 = {
 'climb_ok': ('climb', UP, lt, f'o.ret.toNat == {u3} && {end}'),
 'climb_equal_bad': ('climb', UP, 'l.toNat ≤ f.toNat', f'o.ret.toNat == {u3} && {end}'),
 'climb_above_ok': ('climb', UP, 'true', end),
 'climb_above_bad': ('climb', UP, 'true', f'o.ret.toNat == (if {lt} then {u3} else if l.toNat == f.toNat then 768 else {u3}) && {end}'),
 'climb_255_bad': ('climb', UP, lt, f'o.ret.toNat == (if f.toNat - l.toNat == 255 then 764 else {u3}) && {end}'),
 'climb_last_bad': ('climb', UP, lt, f'o.ret.toNat == {u3} && m == [f.setWidth 8 - 1]'),
 'climb_count_ok': ('climb', UP, 'true', f'o.ret.toNat == (if {lt} then {u3} else 3 * (256 + f.toNat - l.toNat)) && {end}'),
 'climb2_bad': ('climb2', UP, lt, ANY),
 'alias_reg_bad': ('alias', (TK[0], TK[1], TK[2], '[0, 9], [[2, 0, 0, 0]]'), 't.length == 4 && k.toNat == 0 && (t.getD 0 0).toNat < n.toNat', ANY),
}
C.update(C2)
Z = lambda sig, w: ('[f], [[l]]', '[f], [[_l]], [m]', sig, w)
ZU = Z([R, B], '[9], [[0]]'); ZH = Z([R, B], '[210], [[200]]'); ZD = Z([R, B], '[9], [[255]]'); ZW = Z([R, W], '[9], [[0]]')
NR = ('[], [[l, e]]', '[], [[_l, e]], [m]', [R], '[], [[0, 9]]'); CZ = ('[], [[c], [e]]', '[], [[_c], [_e]], [_c1, _e1]', [R, R], '[], [[0], [5]]')
l0 = 'l == 0'; f3 = '3 * f.toNat'
C3 = {
 'lit_ok': ('climb', ZU, f'{l0} && 0 < f.toNat', f'o.ret.toNat == {f3} && {end}'),
 'lit_any_ok': ('climb', ZU, l0, f'o.ret.toNat == (if f.toNat == 0 then 768 else {f3}) && {end}'),
 'lit_zero_bad': ('climb', ZU, l0, f'o.ret.toNat == {f3} && {end}'),
 'lit_255_bad': ('climb', ZU, f'{l0} && 0 < f.toNat', f'o.ret.toNat == (if f.toNat == 255 then 764 else {f3}) && {end}'),
 'lit_above_ok': ('climb', ZH, 'l == 200', f'o.ret.toNat == (if 200 < f.toNat then 3 * (f.toNat - 200) else 3 * (f.toNat + 56)) && {end}'),
 'lit_above_bad': ('climb', ZH, 'l == 200', f'o.ret.toNat == (if 200 < f.toNat then 3 * (f.toNat - 200) else 3 * (f.toNat + 55)) && {end}'),
 'lit_down_ok': ('drain', ZD, 'l == 255 && f.toNat < 255', f'o.ret.toNat == 3 * (255 - f.toNat) && {end}'),
 'lit_two_bad': ('climb2', ZU, f'{l0} && 0 < f.toNat', ANY),
 'lit_top_ok': ('drain_top', ZD, 'l == 255', f'o.ret.toNat == 3 * (255 - f.toNat) && {end}'),
 'lit_top_zero_bad': ('drain_top', ZD, 'l == 255', f'o.ret.toNat == (if f.toNat == 255 then 1 else 3 * (255 - f.toNat)) && {end}'),
 'lit_wide_ok': ('wide', ZW, f'{l0} && 0 < f.toNat && f.toNat < 256', f'o.ret.toNat == {f3} && {end}'),
 'lit_wide_bad': ('wide', ZW, f'{l0} && 0 < f.toNat && f.toNat < 1000', ANY),
 'lit_near_ok': ('near', NR, f'{l0} && 0 < e.toNat', 'o.ret.toNat == 3 * e.toNat && m == [e, e]'),
 'lit_near_move_bad': ('near_move', NR, f'{l0} && 0 < e.toNat', ANY),
 'lit_pace_bad': ('pace', CZ, 'c == 0 && 0 < e.toNat', ANY),
 'lit_alias_bad': ('alias', ('[k, n], [t]', '[_k, _n], [_t], [_u]', [R, W, B], '[1, 9], [[0, 0, 0, 0]]'), 't == [0, 0, 0, 0] && k.toNat < 4 && 0 < n.toNat', ANY),
 'lit_alias_ok': ('alias', ('[k, n], [t]', '[_k, n], [_t], [u]', [R, W, B], '[1, 9], [[0, 0, 0, 0]]'), 't == [0, 0, 0, 0] && 0 < k.toNat && k.toNat < 4 && 0 < n.toNat', 'u.getD 0 0 == n.setWidth 8'),
}
C.update(C3)
for n, (f, (p, q, sig, w), pre, post) in C.items():
    (D / f'{n}.json').write_text(json.dumps({'params': sig, 'returns': 'u32'}))
    (D / f'{n}.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {n}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | {p} => {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | {q} => {post}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨{w}⟩, by decide⟩
end {n}
''')
(D / 'names.json').write_text(json.dumps({n: v[0] for n, v in C.items()}, indent=0))
(D / 'names2.json').write_text(json.dumps({n: v[0] for n, v in C2.items()}, indent=0))
(D / 'names3.json').write_text(json.dumps({n: v[0] for n, v in C3.items()}, indent=0))

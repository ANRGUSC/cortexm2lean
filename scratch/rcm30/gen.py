#!/usr/bin/env python3
"""Review functions for pull request 30. Scratch, not for merging. Bee hives, grain bins, lamp posts: written from the shapes that the rule
must take or refuse. gen.py writes own.c, contracts and ELF files into ex/."""
import json, pathlib, random, subprocess as sp
D = pathlib.Path(__file__).resolve().parent; X = D / 'ex'; R = random.Random(3030)
SIG1 = {"params": [{"kind": "u32"}], "returns": "u32"}
SIG2 = {"params": [{"kind": "u32"}, {"kind": "u32"}], "returns": "u32"}
C = ['#include <stdint.h>']
def steps(n, top, hi=7, lo=1):
    s = sorted(R.sample(range(lo, top), n)); out = []; p = -1
    for a in s:
        v = R.choice([k for k in range(hi) if k != p]); out.append((a, v)); p = v
    return out
def last(l, x, d):  # the contract's meaning: the last in the order of the LIST that starts at or before x
    for a, v in l:
        if a <= x: d = v
    return d
def arr(name, ty, vs, const='const '): C.append(f'static {const}{ty} {name}[{len(vs)}] = {{{",".join(map(str, vs))}}};')
def lst(name, l): return f'def {name} : List (Nat × Nat) := [{", ".join(f"({a}, {v})" for a, v in l)}]\n'
def lean(name, defs, body, two=False):
    pat = '[x, k]' if two else '[x]'; w = '[1, 1]' if two else '[1]'; pre = '[_, _]' if two else '[_]'
    k = ' let c := (k.truncate 32).toNat;' if two else ''
    (X / f'{name}.lean').write_text(f'''import CC2Lean
open CC2Lean
set_option maxRecDepth 100000
namespace {name}
{defs}def pre (i : In) : Bool := match i.scalars, i.regions with
  | {pre}, [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | {pat}, [] => let m := (x.truncate 32).toNat;{k} o.ret.toNat == {body}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨{w}, []⟩, by decide⟩
end {name}
''')
    (X / f'{name}.json').write_text(json.dumps(SIG2 if two else SIG1)); NAMES.append(name)
NAMES = []
F = 'def at_ (l : List (Nat × Nat)) (d c : Nat) : Nat := l.foldl (fun old r => if c < r.1 then old else r.2) d\n'
def table(name, n, f, guard=None, out=0):
    arr(name + '_t', 'uint8_t', [f(i) for i in range(n)])
    C.append(f'uint32_t {name}(uint32_t x) {{ return x < {guard or n} ? {name}_t[x] : {out}; }}')

# ---- controls: true contracts that the new rule must refuse or that sit at its gate
l = steps(300, 6037); table('k_shift', 6000, lambda i: last(l, i + 37, 2)); lean('k_shift', lst('hives', l) + F, 'if m < 6000 then at_ hives 2 (m + 37) else 0')
l = steps(300, 6000); table('k_back', 6000, lambda i: last(l, 5999 - i, 2)); lean('k_back', lst('hives', l) + F, 'if m < 6000 then at_ hives 2 (5999 - m) else 0')
l = steps(200, 6000) + [(a + 20000, v) for a, v in steps(100, 9000)]
table('k_past', 6000, lambda i: last(l, i, 2)); lean('k_past', lst('hives', l) + F, 'if m < 6000 then at_ hives 2 m else 0')
l = steps(300, 6000); R.shuffle(l); table('k_mixed', 6000, lambda i: last(l, i, 2)); lean('k_mixed', lst('hives', l) + F, 'if m < 6000 then at_ hives 2 m else 0')
for n in (255, 256):
    l = steps(n, 6000); table(f'k_{n}', 6000, lambda i: last(l, i, 2)); lean(f'k_{n}', lst('hives', l) + F, 'if m < 6000 then at_ hives 2 m else 0')
for n in (255, 256):  # the gate across definitions, with an argument that the rule refuses
    l = steps(n, 3000); parts = [l[i:i + 32] for i in range(0, n, 32)]
    table(f'k_parts{n}', 6000, lambda i: last(l, i // 2, 2))
    lean(f'k_parts{n}', ''.join(lst(f'row{i}', p) for i, p in enumerate(parts)) + F + f'def hives : List (List (Nat × Nat)) := [{", ".join(f"row{i}" for i in range(len(parts)))}]\n',
         'if m < 6000 then hives.foldl (fun old r => at_ r old (m / 2)) 2 else 0')
l = steps(700, 6037); table('k_700', 6000, lambda i: last(l, i + 37, 2)); lean('k_700', lst('hives', l) + F, 'if m < 6000 then at_ hives 2 (m + 37) else 0')
# no fold: membership in a list of 300 numbers
s = sorted(R.sample(range(5000), 300)); table('k_member', 5000, lambda i: 3 if i in set(s) else 1)
lean('k_member', f'def lit : List Nat := [{", ".join(map(str, s))}]\n', 'if m < 5000 then (if lit.any (· == m) then 3 else 1) else 0')
# a long list in the contract and no table in the code
C.append('uint32_t k_plain(uint32_t x) { return x < 300 ? x * 7 + 3 : 0; }')
lean('k_plain', f'def price : List Nat := [{", ".join(str(7 * i + 3) for i in range(300))}]\n', 'price.getD m 0')
# five paths at the end, each of which refuses the rule once
l = steps(300, 3037); arr('k_paths_t', 'uint8_t', [last(l, i + 37, 2) for i in range(3000)])
C.append('uint32_t k_paths(uint32_t x, uint32_t k) { uint32_t v; if (x >= 3000) return 0; v = k_paths_t[x]; switch (k) { case 1: __asm__ volatile("" : "+r"(v)); return v + 9; '
         'case 2: __asm__ volatile("" : "+r"(v)); return v * 5; case 3: __asm__ volatile("" : "+r"(v)); return v ^ 1; case 4: __asm__ volatile("" : "+r"(v)); return v << 3; } return v; }')
lean('k_paths', lst('hives', l) + F, 'if m < 3000 then (let v := at_ hives 2 (m + 37); if c = 1 then v + 9 else if c = 2 then v * 5 else if c = 3 then v ^^^ 1 else if c = 4 then v * 8 else v) else 0', True)

# ---- true contracts that the rule is for
l = steps(400, 11999, 12)
bins = []; idx = []
for b in range(0, 12000, 32):
    t = tuple(last(l, i, 4) for i in range(b, b + 32))
    if t not in bins: bins.append(t)
    idx.append(bins.index(t))
n2 = len(bins)
def staged(name, idx, bins, recs, ety='uint16_t'):
    arr(name + '_a', ety, idx); arr(name + '_b', 'uint8_t', [v for t in bins for v in t])
    C.append(f'typedef struct {{ uint32_t mass; uint8_t pick; uint8_t big[3]; uint32_t sum; }} {name}_r;')
    C.append(f'static const {name}_r {name}_c[{len(recs)}] = {{{",".join(f"{{{a}u,{p},{{200,201,202}},{z}u}}" for a, p, z in recs)}}};')
    arr(name + '_d', 'uint16_t', [900 + 11 * j for j in range(12)])
    C.append(f'uint32_t {name}(uint32_t x) {{ return x < 12000 ? {name}_d[{name}_c[{name}_b[{name}_a[x >> 5] * 32u + (x & 31)]].pick] : 7; }}')
recs = [(4000000000 - 7 * i, i, 3000000000 + i) for i in range(12)]
LC = lst('bins', l) + F; CC = 'if m < 12000 then 900 + 11 * at_ bins 4 m else 7'
staged('g_staged', idx, bins, recs); lean('g_staged', LC, CC)
l2 = []  # a start twice: the later one counts
for a, v in steps(300, 6000): l2 += [(a, (v + 3) % 7), (a, v)] if a % 9 == 0 else [(a, v)]
table('g_twice', 6000, lambda i: last(l2, i, 2)); lean('g_twice', lst('hives', l2) + F, 'if m < 6000 then at_ hives 2 m else 0')

# ---- false contracts or functions: none may be proved
b2 = [list(t) for t in bins]; b2[n2 // 2][17] = (b2[n2 // 2][17] + 1) % 12; staged('w_entry2', idx, b2, recs); lean('w_entry2', LC, CC)
i2 = list(idx); i2[200] = (i2[200] + 1) % n2; staged('w_entry1', i2, bins, recs); lean('w_entry1', LC, CC)
i3 = list(idx); i3[374] = n2; staged('w_beyond', i3, bins, recs); lean('w_beyond', LC, CC)     # one entry reads past the end of the second table
r2 = list(recs); r2[5] = (recs[5][0], 6, recs[5][2]); staged('w_record', idx, bins, r2); lean('w_record', LC, CC)  # one record has another class
r3 = list(recs); r3[11] = (recs[11][0], 12, recs[11][2]); staged('w_pick', idx, bins, r3); lean('w_pick', LC, CC)  # the small field points past the last table
def bad(name, l2, k0=4, hi=12000, out=7): staged(name, idx, bins, recs); lean(name, lst('bins', l2) + F, f'if m < {hi} then 900 + 11 * at_ bins {k0} m else {out}')
m = list(l); j = next(i for i in range(200, 399) if m[i + 1][0] - m[i][0] > 2); m[j] = (m[j][0] + 1, m[j][1]); bad('w_move', m)
m = list(l); m[-1] = (m[-1][0] + 1, m[-1][1]); bad('w_movelast', m)
m = list(l); m[128] = (m[128][0], (m[128][1] + 1) % 12); bad('w_value', m)      # first run of the second stretch of 128
bad('w_before', l, k0=5); bad('w_edge', l, hi=12001); bad('w_outside', l, out=8)
m = list(l); m[10], m[11] = m[11], m[10]; bad('w_swapped', m)
l3 = [(a, v) for a, v in l2]; table('w_twice', 6000, lambda i: last(sorted(l3, key=lambda p: (p[0], -l3.index(p))), i, 2)); lean('w_twice', lst('hives', l3) + F, 'if m < 6000 then at_ hives 2 m else 0')
# the stride wraps: entry 300 of a 32-bit table times 24 is 2^32 + 8, so another field is read there
e = [i % 50 for i in range(3000)]; e[300] = 0x0AAAAAAB; arr('w_wrap_a', 'uint32_t', e)
C.append('typedef struct { uint32_t pick, a, b, c, d, e; } w_wrap_r;')
C.append(f'static const w_wrap_r w_wrap_b[50] = {{{",".join(f"{{{i % 9},70000,{80000 + i},90000,5,6}}" for i in range(50))}}};')
C.append('uint32_t w_wrap(uint32_t x) { return x < 3000 ? w_wrap_b[w_wrap_a[x]].pick : 0; }')
lean('w_wrap', '', 'if m < 3000 then (if m = 300 then 0 else m % 50 % 9) else 0')
e = [i % 50 for i in range(3000)]; arr('g_stride_a', 'uint32_t', e); C.append('#define g_stride_b w_wrap_b')
C.append('uint32_t g_stride(uint32_t x) { return x < 3000 ? g_stride_b[g_stride_a[x]].pick : 0; }'); lean('g_stride', '', 'if m < 3000 then m % 50 % 9 else 0')
C.append('uint32_t w_stride(uint32_t x) { return x < 3000 ? g_stride_b[g_stride_a[x]].a : 0; }'); lean('w_stride', '', 'if m < 3000 then m % 50 % 9 else 0')
# writable first table, with a function that writes to it
l = steps(300, 6000); arr('w_ram_t', 'uint8_t', [last(l, i, 2) for i in range(6000)], '')
C.append('void w_ram_set(uint32_t i, uint8_t v) { if (i < 6000) w_ram_t[i] = v; }')
C.append('uint32_t w_ram(uint32_t x) { return x < 6000 ? w_ram_t[x] : 0; }'); lean('w_ram', lst('hives', l) + F, 'if m < 6000 then at_ hives 2 m else 0')

# as w_wrap, with sorted runs as the contract, so that the true partner is one the rule is for
l = steps(300, 3000, 9); base = [last(l, i, 4) for i in range(3000)]; e = [9 * (i % 5) + v for i, v in enumerate(base)]
q = next(i for i in range(300, 3000) if base[i] != 0 and base[i] != 4)
def wrap(name, e):
    arr(name + '_a', 'uint32_t', e); C.append(f'uint32_t {name}(uint32_t x) {{ return x < 3000 ? wrap_b[{name}_a[x]].pick : 0; }}')
    lean(name, lst('bins', l) + F, 'if m < 3000 then at_ bins 4 m else 0')
C.append(f'static const w_wrap_r wrap_b[45] = {{{",".join(f"{{{i % 9},70000,{80000 + i},90000,5,6}}" for i in range(45))}}};')
wrap('g_wrap', e); e2 = list(e); e2[q] = 0x0AAAAAAB; wrap('w_wrap2', e2)
e3 = list(e); e3[q] = e[q] + 1 if e[q] < 44 else 0; wrap('w_step', e3)

# a writable table of 1024 entries, 260 runs: true and false for the start values. Never unconditional; the false one never start-data either
l = steps(260, 1024); arr('r_true_t', 'uint8_t', [last(l, i, 2) for i in range(1024)], ''); m = list(l)
j = next(i for i in range(100, 259) if m[i + 1][0] - m[i][0] > 2); m[j] = (m[j][0] + 1, m[j][1])
C.append('void r_set(uint32_t i, uint8_t v) { if (i < 1024) r_true_t[i] = v; }')
for n, q in (('r_true', l), ('r_false', m)):
    C.append(f'uint32_t {n}(uint32_t x) {{ return x < 1024 ? r_true_t[x] : 0; }}'); lean(n, lst('hives', q) + F, 'if m < 1024 then at_ hives 2 m else 0')

(D / 'own.c').write_text('\n'.join(C) + '\n')
for p, t in (('armv6m', 'thumbv6m-none-eabi'), ('armv7m', 'thumbv7m-none-eabi')):
    sp.run(['clang', '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', '-fdata-sections', f'--target={t}', '-c', D / 'own.c', '-o', f'/tmp/rcm30-{p}.o'], check=True)
    for n in NAMES:
        keep = ['-u', 'w_ram_set'] if n == 'w_ram' else ['-u', 'r_set'] if n[:2] == 'r_' else []
        sp.run(['ld.lld', '-static', '--gc-sections', '--build-id=none', '-T', D.parents[1] / 'bench/image.ld', '-e', n, '-u', n, *keep, f'/tmp/rcm30-{p}.o', '-o', X / f'{n}-{p}.elf'], check=True)
(D / 'names.txt').write_text('\n'.join(NAMES) + '\n'); print(len(NAMES), *NAMES)

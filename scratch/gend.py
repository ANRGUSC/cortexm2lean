import json, pathlib, subprocess as sp, glob
D = pathlib.Path(__file__).parent / 'ex'
u = lambda *k: [{'kind': x} for x in k]
L = [glob.glob(sp.run(['rustc', '--print', 'sysroot'], capture_output=True, text=True).stdout.strip() + '/lib/rustlib/thumbv6m-none-eabi/lib/libcompiler_builtins*.rlib')[0]]
W = '.setWidth 32 : BitVec 32)'
C = {
 'sweets_ok': ('sweets', 'bag, kids, i', '', '0 < kids.toNat && bag.toNat < 2^32 && kids.toNat < 2^32 && i.toNat < 2^32', 'o.ret.toNat == bag.toNat / kids.toNat + if i.toNat < bag.toNat % kids.toNat then 1 else 0', u('u32','u32','u32'), 'u32', '[7, 2, 0], []'),
 'sweets_bad': ('sweets', 'bag, kids, i', '', '0 < kids.toNat && bag.toNat < 2^32 && kids.toNat < 2^32 && i.toNat < 2^32', 'o.ret.toNat == bag.toNat / kids.toNat + if i.toNat ≤ bag.toNat % kids.toNat then 1 else 0', u('u32','u32','u32'), 'u32', '[7, 2, 0], []'),
 'sweets_zero': ('sweets', 'bag, kids, i', '', 'bag.toNat < 2^32 && kids.toNat < 2^32 && i.toNat < 2^32', 'o.ret.toNat == bag.toNat / kids.toNat + if i.toNat < bag.toNat % kids.toNat then 1 else 0', u('u32','u32','u32'), 'u32', '[7, 2, 0], []'),
 'settle_ok': ('settle', 'b, n', 'p', 'p.length == 8 && b.toNat < 2^32 && n.toNat < 2^32 && decide (0 < (n'+W+'.toInt)',
   'o.regions.length == 1 && (o.regions.getD 0 []).length == 8 && ((((o.regions.getD 0 []).getD 3 0) ++ ((o.regions.getD 0 []).getD 2 0) ++ ((o.regions.getD 0 []).getD 1 0) ++ ((o.regions.getD 0 []).getD 0 0) : BitVec 32)).toInt == (b'+W+'.toInt.tdiv (n'+W+'.toInt && ((((o.regions.getD 0 []).getD 7 0) ++ ((o.regions.getD 0 []).getD 6 0) ++ ((o.regions.getD 0 []).getD 5 0) ++ ((o.regions.getD 0 []).getD 4 0) : BitVec 32)).toInt == (b'+W+'.toInt.tmod (n'+W+'.toInt', u('u32','u32') + [{'kind':'region','mode':'inout'}], 'void', '[7, 2], [[0,0,0,0,0,0,0,0]]'),
 'bucket_ok': ('bucket', 'h, n', '', '0 < n.toNat && h.toNat < 2^32 && n.toNat < 2^32', 'o.ret.toNat == h.toNat % n.toNat && decide (o.ret.toNat < n.toNat)', u('u32','u32'), 'u32', '[7, 2], []'),
 'usage_ok': ('usage', 'm, h', '', 'm.toNat < 2^32 && h.toNat < 2^32', 'o.ret.toNat == m.toNat / h.toNat', u('u32','u32'), 'u32', '[7, 2], []'),
 'shelves_ok': ('shelves', 'n, k', '', 'n.toNat < 128 && 8 ≤ k.toNat && k.toNat < 256', 'o.ret.toNat == n.toNat / k.toNat', u('u8','u8'), 'u32', '[7, 9], []'),
 'shelf7_ok': ('shelves', 'n, k', '', 'n.toNat < 256 && 7 ≤ k.toNat && k.toNat < 11', 'o.ret.toNat == n.toNat / k.toNat', u('u8','u8'), 'u32', '[7, 9], []'),
 'rooms_ok': ('rooms', 'a, b, k', '', 'a.toNat < 64 && b.toNat < 64 && k.toNat = 9', 'o.ret.toNat == a.toNat / 9 + b.toNat / 9', u('u8','u8','u8'), 'u32', '[7, 7, 9], []'),
 'shelf3_ok': ('shelves', 'n, k', '', 'n.toNat < 32 && 8 ≤ k.toNat && k.toNat < 16', 'o.ret.toNat == n.toNat / k.toNat', u('u8','u8'), 'u32', '[7, 9], []'),
 'shelf9_ok': ('shelves', 'n, k', '', 'n.toNat < 96 && k.toNat = 9', 'o.ret.toNat == n.toNat / 9', u('u8','u8'), 'u32', '[7, 9], []'),
 'shelf5_ok': ('shelves', 'n, k', '', 'n.toNat < 256 && k.toNat = 5', 'o.ret.toNat == n.toNat / 5', u('u8','u8'), 'u32', '[7, 5], []'),
 'locker_ok': ('locker', 'n', '', 'n.toNat < 2^32', 'o.ret.toNat == n.toNat / 5 * 2 + (if n.toNat % 5 = 0 then 0 else if n.toNat % 5 = 1 then 7 else if n.toNat % 5 = 2 then 4 else if n.toNat % 5 = 3 then 5 else 2)', u('u32'), 'u32', '[7], []'),
 'octets_ok': ('octets', 'n', '', 'n.toNat < 2^32', 'o.ret.toNat == if n.toNat / 7 < 2^29 then n.toNat / 7 * 8 + 1 else 0', u('u32'), 'u32', '[7], []'),
 'storey_ok': ('storey', 'h, p', '', 'h.toNat < 2^32 && 0 < p.toNat && p.toNat < 256', '(o.ret'+W+'.toInt == (h'+W+'.toInt / (p.toNat : Int)', u('i32','u8'), 'i32', '[7, 3], []'),
 'quota_ok': ('quota', 'c, n', '', 'c.toNat < 2^32 && n.toNat < 2^32 && decide (0 < (n'+W+'.toInt)', '(o.ret'+W+'.toInt == (c'+W+'.toInt.tdiv (n'+W+'.toInt', u('i32','i32'), 'i32', '[7, 3], []'),
 'dozens_ok': ('dozens', 'n', '', 'n.toNat < 256', 'o.ret.toNat == n.toNat / 12', u('u8'), 'u32', '[7], []'),
 'clock24_ok': ('clock24', 'n', '', 'n.toNat < 1440', 'o.ret.toNat == 256 * (n.toNat / 60) + n.toNat % 60', u('u16'), 'u32', '[7], []'),
 'rows9_ok': ('rows9', 'n', '', 'n.toNat < 600', 'o.ret.toNat == 2 * (n.toNat / 9) + if n.toNat % 9 = 0 then 0 else 1', u('u16'), 'u32', '[7], []'),
}
for n, (fn, sc, rg, pre, post, ps, ret, wit) in C.items():
    pat = f'[{sc}], [{rg}]'
    (D / f'{n}.json').write_text(json.dumps({'params': ps, 'returns': ret}) + '\n')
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
theorem witness : ∃ i, contract.pre i = true := ⟨⟨{wit}⟩, by decide⟩
end {n}
''')
    sp.run(['clang', '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', '--target=thumbv6m-none-eabi', '-c', D / 'd.c', '-o', '/tmp/d.o'], check=True)
    sp.run(['ld.lld', '-static', '--gc-sections', '--build-id=none', '-T', 'bench/image.ld', '-e', fn, '-u', fn, '/tmp/d.o', *L, '-o', D / f'{n}-armv6m.elf'], check=True)

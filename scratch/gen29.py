import json, pathlib, subprocess as sp
D = pathlib.Path(__file__).parent / 'ex'
R = lambda m: {'kind': 'region', 'mode': m}
band = lambda v: f'(if {v}.toNat < 10 then 1 else if {v}.toNat < 30 then {v}.toNat + 2 else if {v}.toNat < 70 then 77 else if {v}.toNat < 1000 then (({v}.setWidth 32 : BitVec 32) ^^^ 5#32).toNat else 0)'
def keys(x4, end): return 'i.regions == o.regions && o.ret.toNat == ' + ''.join(f'if (k.getD {i} 0).toNat = {64+i} then {x4 if i == 4 else 3*i+1} else ' for i in range(6)) + str(end)
C = {
 'keys_ok': ('keys', '[], [k]', 'k.length == 6', keys(13, 200), [R('in')], 'u32', '⟨[], [[0, 0, 0, 0, 0, 0]]⟩'),
 'keys_exit': ('keys', '[], [k]', 'k.length == 6', keys(14, 200), [R('in')], 'u32', '⟨[], [[0, 0, 0, 0, 0, 0]]⟩'),
 'keys_end': ('keys', '[], [k]', 'k.length == 6', keys(13, 201), [R('in')], 'u32', '⟨[], [[0, 0, 0, 0, 0, 0]]⟩'),
 'coat_ok': ('coat', '[n, k], [p]', 'p.length == n.toNat && n.toNat ≤ 200', 'o.regions == [List.replicate n.toNat ((k.setWidth 8 : BitVec 8) ^^^ 21#8)]', [R('inout'), {'kind': 'u32'}, {'kind': 'u8'}], 'void', '⟨[1, 1], [[0]]⟩'),
 'coat_bad': ('coat', '[n, k], [p]', 'p.length == n.toNat && n.toNat ≤ 200', 'o.regions == [List.replicate n.toNat ((k.setWidth 8 : BitVec 8) ||| 21#8)]', [R('inout'), {'kind': 'u32'}, {'kind': 'u8'}], 'void', '⟨[1, 1], [[0]]⟩'),
 'bands_ok': ('bands', '[a, b], []', 'true', f'o.ret.toNat == {band("a")} + 3 * {band("b")}', [{'kind': 'u32'}] * 2, 'u32', '⟨[1, 1], []⟩'),
 'bands_bad': ('bands', '[a, b], []', 'true', f'o.ret.toNat == {band("a")} + 3 * {band("b").replace("77", "78")}', [{'kind': 'u32'}] * 2, 'u32', '⟨[1, 1], []⟩'),
}
for n, (fn, pat, pre, post, ps, ret, wit) in C.items():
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
theorem witness : ∃ i, contract.pre i = true := ⟨{wit}, by decide⟩
end {n}
''')
    for p, t in (('armv6m', 'thumbv6m-none-eabi'), ('armv7m', 'thumbv7m-none-eabi')):
        sp.run(['clang', '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', f'--target={t}', '-c', D / 'r.c', '-o', '/tmp/r29.o'], check=True, stderr=sp.DEVNULL)
        sp.run(['ld.lld', '-static', '--gc-sections', '--build-id=none', '-T', 'bench/image.ld', '-e', fn, '-u', fn, '/tmp/r29.o', '-o', D / f'{n}-{p}.elf'], check=True)

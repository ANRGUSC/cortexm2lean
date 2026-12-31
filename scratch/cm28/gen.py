"""Own functions of the independent review of pull request 28. Scratch, not for merging.  gen.py OUT : C, ELF, contracts, and a run of each in unicorn."""
import json, os, pathlib, random, shutil, subprocess as sp, sys, tempfile
O = pathlib.Path(__file__).resolve().parent; ROOT = O.parents[1]; EX = O / 'ex'; EX.mkdir(exist_ok=True)
arc = [(k * k // 8 + 5) % 4096 for k in range(3000)]
arcbad = arc[:]; arcbad[2222] += 1
b8k = [(5 * k + k // 16) % 256 for k in range(8192)]
kind = [(7 * p) % 8 for p in range(150)]
kindbad = kind[:]; kindbad[77] ^= 1
kindout = kind[:]; kindout[77] = 200
shade = [k * 100 + l * 3 for k in range(8) for l in range(32)]
chill = [(11 * k) % 256 - 128 for k in range(5000)]
def tab(ct, n, v, q='static const', sec='.rodata'): return f'{q} {ct} {n}[{len(v)}] __attribute__((section("{sec}.{n}"))) = {{{",".join(map(str, v))}}};\n'
C = '#include <stdint.h>\ntypedef uint32_t u; typedef uint8_t b; typedef uint16_t h;\n'
C += tab('h', 'arc', arc) + tab('h', 'arcbad', arcbad) + tab('b', 'b8k', b8k) + tab('b', 'kind', kind) + tab('b', 'kindbad', kindbad) + tab('b', 'kindout', kindout)
C += tab('h', 'shade', shade) + tab('int8_t', 'chill', chill) + tab('b', 'hop', [(3 * k + 2) % 8 for k in range(10)]) + tab('b', 'mul', [(7 * k + 3) % 256 for k in range(100)])
C += tab('b', 'turns', [k % 6 for k in range(100)]) + tab('b', 'grid', [(a * b + a) % 16 for a in range(8) for b in range(8)])
C += tab('h', 'arcram', arc, '', '.data')
C += 'struct two { h a[3000]; h z[64]; }; static const struct two pair __attribute__((section(".rodata.pair"))) = {{' + ','.join(map(str, arc)) + '},{9,9,9}};\n'
rise = [(3*j+1)%256 for j in range(200)]; risebad = rise[:]; risebad[111] ^= 4
C += tab('b', 'rise', rise) + tab('b', 'risebad', risebad) + tab('b', 'ram64', [(7*k+3)%256 for k in range(64)], '', '.data') + tab('b', 'ram8', [(7*k+3)%256 for k in range(3000)], '', '.data')
C += tab('b', 'cnt', [5*k%16 for k in range(100)]) + tab('b', 'odd', [(7*k+3)%251 for k in range(1200)])
page = [3*k%8 for k in range(19)]; pagebad = page[:]; pagebad[7] ^= 2; pageout = page[:]; pageout[7] = 200
wave = [(3*j+1)%256 for j in range(704)]; wavebad = wave[:]; wavebad[300] ^= 1
for n_, v_ in (('page', page), ('pagebad', pagebad), ('pageout', pageout), ('wave', wave), ('wavebad', wavebad)): C += tab('b', n_, v_)
F = {}   # name: (params, C body, pre, post, tables read in python: model)
def f(n, ps, body, post, model=None, pre='true'): F[n] = (ps, body, pre, post, model)
R = 'o.ret.toNat == '
f('k_small', 1, 'return x<10?hop[x]:77;', R + 'if x < 10 then (3*x+2)%8 else 77', lambda x: (3*x+2)%8 if x < 10 else 77)
f('k_mask', 1, 'return grid[x&63];', R + '((x%64/8)*(x%8)+x%64/8)%16', lambda x: ((x%64//8)*(x%8)+x%64//8)%16)
f('k_unused', 1, 'if(x<8192)(void)*(volatile const b*)&b8k[x]; return x^9;', 'o.ret.truncate 32 == ((BitVec.ofNat 32 x) ^^^ 9#32)', lambda x: x ^ 9)
f('k_either', 1, 'if(x<8192) return (*(volatile const b*)&b8k[x]&4)?1:2; return 1;', '(o.ret.toNat == 1 || o.ret.toNat == 2)', None)
f('k_loop', 1, 'u s=0; if(x>8) return 0; for(u i=0;i<x;i++) s+=mul[i]; return s;', R + 'if x ≤ 8 then (List.range x).foldl (fun s i => s + (7*i+3)%256) 0 else 0', lambda x: sum((7*i+3)%256 for i in range(x)) if x <= 8 else 0)
f('k_prod', 2, 'return x<10&&y<10?mul[x*y]:0;', R + 'if x < 10 ∧ y < 10 then (7*(x*y)+3)%256 else 0', lambda x, y: (7*x*y+3)%256 if x < 10 and y < 10 else 0)
f('k_turns', 2, 'if(x>=10||y>=10) return 0; u r=1; for(u i=0,n=turns[x*y];i<n;i++){ r=(r*3)^i; __asm__ volatile(""); } return r;',
  R + 'if x < 10 ∧ y < 10 then (List.range ((x*y)%6)).foldl (fun r i => (r*3) ^^^ i) 1 else 0', 'turns')
f('k_two', 2, 'return grid[(x&7)*8+(y&7)];', R + '((x%8)*(y%8)+x%8)%16', lambda x, y: ((x%8)*(y%8)+x%8)%16)
f('k_4096', 1, 'return x<4096?b8k[x]:0;', R + 'if x < 4096 then (5*x+x/16)%256 else 0', lambda x: (5*x+x//16)%256 if x < 4096 else 0)
f('k_chain', 1, 'return x<10?mul[hop[x]]:0;', R + 'if x < 10 then (7*((3*x+2)%8)+3)%256 else 0', lambda x: (7*((3*x+2)%8)+3)%256 if x < 10 else 0)
f('k_far', 1, 'return x<16||(x>=1000&&x<1016)?b8k[x]:0;', R + 'if x < 16 ∨ (1000 ≤ x ∧ x < 1016) then (5*x+x/16)%256 else 0', lambda x: (5*x+x//16)%256 if x < 16 or 1000 <= x < 1016 else 0)
f('q_square', 1, 'return x<60?b8k[x*x]:0;', R + 'if x < 60 then (5*(x*x)+x*x/16)%256 else 0', lambda x: (5*x*x+x*x//16)%256 if x < 60 else 0)
f('q_small', 1, 'return x<60?mul[(x*x)>>6]:0;', R + 'if x < 60 then (7*(x*x/64)+3)%256 else 0', lambda x: (7*(x*x//64)+3)%256 if x < 60 else 0)
f('q_turns', 1, 'if(x>=50) return 0; u r=1; for(u i=0,n=turns[(x*x)>>5];i<n;i++){ r=(r*3)^i; __asm__ volatile(""); } return r;',
  R + 'if x < 50 then (List.range ((x*x/32)%6)).foldl (fun r i => (r*3) ^^^ i) 1 else 0', None)
f('q_under', 2, 'if(y>20||x>=y) return 3; return b8k[x]>=0?x+y:0;', R + 'if y > 20 ∨ x ≥ y then 3 else x + y', lambda x, y: 3 if y > 20 or x >= y else x+y)
f('q_drop', 2, 'if(y>20||x>=y) return 3; (void)*(volatile const h*)&arc[x]; return x+y;', R + 'if y > 20 ∨ x ≥ y then 3 else x + y', lambda x, y: 3 if y > 20 or x >= y else x+y)
U = R + 'if x < 4800 then (3*(24*((x/32*7)%8) + x%32) + 1)%256 else 1'
um = lambda x: (3*(24*((x//32*7)%8) + x%32) + 1)%256 if x < 4800 else 1
f('u_ok', 1, 'return x<4800?rise[kind[x/32]*24u+x%32]:1;', U, um)
f('u_point_bad', 1, 'return x<4800?rise[kind[x/32]*24u+x%32]:1;', R + '(if x < 4800 then (3*(24*((x/32*7)%8) + x%32) + 1)%256 else 1) + (if x = 4321 then 1 else 0)')
f('u_first_bad', 1, 'return x<4800?rise[kindbad[x/32]*24u+x%32]:1;', U)
f('u_second_bad', 1, 'return x<4800?risebad[kind[x/32]*24u+x%32]:1;', U)
f('u_out_bad', 1, 'return x<4800?rise[kindout[x/32]*24u+x%32]:1;', '(x/32 == 77 || ' + U + ')')
f('w_ram64', 1, 'return x<64?ram64[x]:7;', R + 'if x < 64 then (7*x+3)%256 else 7', lambda x: (7*x+3)%256 if x < 64 else 7)
f('w_ram3000', 1, 'return x<3000?ram8[x]:7;', R + 'if x < 3000 then (7*x+3)%256 else 7', lambda x: (7*x+3)%256 if x < 3000 else 7)
f('a_wild2_bad', 1, 'return x<3000||x==0x70000000u?arc[x]:7;', '(x == 0x70000000 || ' + R + 'if x < 3000 then (x*x/8+5)%4096 else 7)')
f('r_count', 1, 'if(x>=72) return 0; u r=1; for(u i=0,n=cnt[(x*x)>>6];i<n;i++){ r=(r*3)^i; __asm__ volatile(""); } return r;',
  R + 'if x < 72 then ((List.range (x*x/64*5%16)).foldl (fun r i => (r*3) ^^^ i) 1) % 4294967296 else 0', None)
f('r_scale', 2, 'return x<60?odd[(x*x)>>2]*y:0;', R + 'if x < 60 then ((7*(x*x/4)+3)%251*y)%4294967296 else 0', lambda x, y: ((7*(x*x//4)+3)%251*y)%2**32 if x < 60 else 0)
f('r_shift', 2, 'return x<60?y<<cnt[(x*x)>>6]:0;', R + 'if x < 60 then (y*2^(x*x/64*5%16))%4294967296 else 0', lambda x, y: (y << (x*x//64*5%16)) % 2**32 if x < 60 else 0)
f('r_odd', 1, 'return x<70?odd[(x*x)>>3]:0;', R + 'if x < 70 then (7*(x*x/8)+3)%251 else 0', lambda x: (7*(x*x//8)+3)%251 if x < 70 else 0)
f('r_chain', 1, 'return x<70?odd[cnt[(x*x)>>6]*(x+3)]:0;', R + 'if x < 70 then (7*((x*x/64*5%16)*(x+3))+3)%251 else 0', lambda x: (7*((x*x//64*5%16)*(x+3))+3)%251 if x < 70 else 0)
f('r_cube', 1, 'return x<20?odd[x*x*x>>3]:0;', R + 'if x < 20 then (7*(x*x*x/8)+3)%251 else 0', lambda x: (7*(x*x*x//8)+3)%251 if x < 20 else 0)
V = R + 'if x < 4864 then (3*(64*((x/256*3)%8) + x%256) + 1)%256 else 1'
vm = lambda x: (3*(64*((x//256*3)%8) + x%256) + 1)%256 if x < 4864 else 1
f('v_ok', 1, 'return x<4864?wave[page[x>>8]*64u+(x&255)]:1;', V, vm)
f('v_point_bad', 1, 'return x<4864?wave[page[x>>8]*64u+(x&255)]:1;', R + '(if x < 4864 then (3*(64*((x/256*3)%8) + x%256) + 1)%256 else 1) + (if x = 4321 then 1 else 0)')
f('v_first_bad', 1, 'return x<4864?wave[pagebad[x>>8]*64u+(x&255)]:1;', V)
f('v_second_bad', 1, 'return x<4864?wavebad[page[x>>8]*64u+(x&255)]:1;', V)
f('v_out_bad', 1, 'return x<4864?wave[pageout[x>>8]*64u+(x&255)]:1;', '(x/256 == 7 || ' + V + ')')
ARC = lambda n: R + f'if x < {n} then (x*x/8+5)%4096 else 7'
arcm = lambda x: (x*x//8+5)%4096 if x < 3000 else 7
f('a_ok', 1, 'return x<3000?arc[x]:7;', ARC(3000), arcm)
f('a_entry_bad', 1, 'return x<3000?arcbad[x]:7;', ARC(3000))
f('a_short_bad', 1, 'return x<3000?arc[x]:7;', ARC(2999))
f('a_long_bad', 1, 'return x<3000?arc[x]:7;', ARC(3001))
f('a_top_bad', 1, 'return x<3000?arc[x]:7;', R + 'if x < 3000 then (x*x/8+5)%4096 else if x = 4294967295 then 8 else 7')
f('a_next_bad', 1, 'const h*p=(const h*)&pair; __asm__("":"+r"(p)); return x<=3000?p[x]:7;', ARC(3001))
f('a_next_ok', 1, 'const h*p=(const h*)&pair; __asm__("":"+r"(p)); return x<=3000?p[x]:7;', '(x == 3000 || ' + ARC(3000) + ')')
f('a_end_bad', 1, 'return x<=3000?arc[x]:7;', '(x == 3000 || ' + ARC(3000) + ')')
f('a_wild_bad', 1, 'return x<3000||x==0x7ffffff0u?arc[x]:7;', '(x == 2147483632 || ' + ARC(3000) + ')')
f('w_ram_cond', 1, 'return x<3000?arcram[x]:7;', ARC(3000), arcm)
f('w_store_bad', 1, 'if(x<3000){ ((volatile h*)arc)[5]=9; return ((volatile const h*)arc)[x]; } return 7;', ARC(3000))
f('w_ramstore_bad', 1, 'if(x<3000){ arcram[5]=9; return ((volatile const h*)arcram)[x]; } return 7;', ARC(3000))
T = R + 'if x < 4800 then ((x/32*7)%8)*100 + x%32*3 else 1'
f('t_ok', 1, 'return x<4800?shade[kind[x/32]*32+x%32]:1;', T, lambda x: ((x//32*7)%8)*100 + x%32*3 if x < 4800 else 1)
f('t_point_bad', 1, 'return x<4800?shade[kind[x/32]*32+x%32]:1;', T.replace('x%32*3 else', 'x%32*3 + (if x = 4321 then 1 else 0) else'))
f('t_first_bad', 1, 'return x<4800?shade[kindbad[x/32]*32+x%32]:1;', T)
f('t_out_bad', 1, 'return x<4800?shade[kindout[x/32]*32+x%32]:1;', '(x/32 == 77 || ' + T + ')')
f('s_ok', 1, 'return (u)(x<5000?(int32_t)chill[x]:0);', R + 'if x < 5000 then ((11*x)%256 + 4294967168)%4294967296 else 0', lambda x: ((11*x)%256 - 128) % 2**32 if x < 5000 else 0)
f('s_bad', 1, 'return (u)(x<5000?(int32_t)chill[x]:0);', R + 'if x < 5000 then ((11*x)%256 + 128)%256 else 0')
for n, (ps, body, *_ ) in F.items(): C += f'u {n}({"u x" if ps == 1 else "u x,u y"}){{{body}}}\n'
(O / 'own.c').write_text(C)
for n, (ps, body, pre, post, _) in F.items():
    v = ['x', 'y'][:ps]
    (EX / f'{n}.json').write_text(json.dumps({'params': [{'kind': 'u32'}] * ps, 'returns': 'u32'}) + '\n')
    let = '; '.join(f'let {a} := (s{a}.truncate 32).toNat' for a in v)
    (EX / f'{n}.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {n}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [{", ".join("_" * ps)}], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [{", ".join("s" + a for a in v)}], [] => {let}; {post}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[{", ".join("1" * ps)}],[]⟩, by decide⟩
end {n}
''')
from unicorn import Uc, UC_ARCH_ARM, UC_MODE_THUMB, UC_MODE_MCLASS
from unicorn.arm_const import *
from elftools.elf.elffile import ELFFile
random.seed(1)
def turns(x, y):
    if x >= 10 or y >= 10: return 0
    r = 1
    for i in range(x*y % 6): r = (r*3) ^ i
    return r
with tempfile.TemporaryDirectory() as t:
    for p in ('armv6m', 'armv7m'):
        sp.run(['clang', '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', f'--target=thumb{p[3:]}-none-eabi', '-c', O / 'own.c', '-o', f'{t}/o'], check=True)
        for n, (ps, _, _, _, model) in F.items():
            e = EX / f'{n}-{p}.elf'
            sp.run(['ld.lld', '-static', '--gc-sections', '--build-id=none', '-T', ROOT / 'bench/image.ld', '-e', n, '-u', n, f'{t}/o', '-o', e], check=True)
            if model is None: continue
            m = turns if model == 'turns' else model
            uc = Uc(UC_ARCH_ARM, UC_MODE_THUMB | UC_MODE_MCLASS); uc.mem_map(0x08000000, 0x40000); uc.mem_map(0x20000000, 0x40000)
            ef = ELFFile(open(e, 'rb'))
            for s in ef.iter_segments():
                if s['p_type'] == 'PT_LOAD' and s['p_filesz']: uc.mem_write(s['p_vaddr'], s.data())
            for k in range(600):
                a = [random.choice([random.randrange(12), random.randrange(6000), random.randrange(2**32), 2999, 3000, 4799, 4800, 4999, 5000, 2**32-1]) for _ in range(ps)]
                uc.reg_write(UC_ARM_REG_SP, 0x20030000); uc.reg_write(UC_ARM_REG_LR, 0x0803fff1)
                for r, x in zip((UC_ARM_REG_R0, UC_ARM_REG_R1), a): uc.reg_write(r, x)
                uc.emu_start(ef['e_entry'] | 1, 0x0803fff0, count=2000)
                assert uc.reg_read(UC_ARM_REG_R0) == m(*a), (n, p, a, uc.reg_read(UC_ARM_REG_R0), m(*a))
print(len(F), 'functions, models agree with the code')

"""Vectors for the Lean machine model from two independent emulators.

Unicorn 2.1.4 (Cortex-M0, Cortex-M3) serves every form it executes. qemu-system-arm serves the forms and
situations that need a system: SVC, BKPT, UDF, CPS, MRS, MSR, hints, exclusives, unaligned faults, exception
entry and return. Nothing here is shared with the Lean model.

One vector per line, hexadecimal: form, profile, ROM base, steps, PC, n, n halfwords of code, the state before
(r0-r12 sp lr xpsr control primask basepri faultmask other-sp ipsr), a kind, the state after (r0-r12 sp lr pc
xpsr control primask basepri faultmask other-sp ipsr), m, m changed RAM bytes, k, k RAM bytes that differ from
the pattern before. ThumbMain.lean lists the kinds. RAM and the rest of ROM hold the pattern `pat`."""
import argparse, collections, json, random, subprocess, sys, tempfile
from forms import Profile, bits, ones

RAM, RSIZE = 0x20000000, 0x1000
ROM = 0x08000000
M32 = 0xFFFFFFFF
# The first 64 bytes of ROM are a vector table: exception n goes to ROM + 0x100 + 4n.
def pat(a): return (a * 73 + a // 256 * 151 + a // 8 * 29 + 41) & 255
def rompat(rom): return b''.join((rom + 0x101 + 4 * n).to_bytes(4, 'little') for n in range(16)) + \
    bytes(pat(rom + i) for i in range(64, 0x1000))
RAMPAT = bytes(pat(RAM + i) for i in range(RSIZE))
EDGE = [0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 63, 64, 100, 127, 128, 255, 256, 257, 0x7FFF, 0x8000, 0xFFFF, 0x10000,
        0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFE, 0xFFFFFFFF, 0xFFFF8000, 0xFFFFFF80, 0xFF, 0x120, 0xAAAAAAAA]

LAST = {'B', 'B.W', 'BL', 'BX', 'BLX', 'TBB', 'TBH'}                      # only at the end of an IT block
NOIT = {'IT', 'CBZ', 'CBNZ', 'CPSIE', 'CPSID', 'B_cond', 'B_cond.W'}
SYSTEM = {'IT', 'SVC', 'UDF', 'UDF.W', 'BKPT', 'YIELD', 'WFE', 'WFI', 'SEV', 'NOP', 'CPSIE', 'CPSID', 'MRS', 'MSR', 'DSB', 'DMB',
          'ISB', 'CLREX', 'YIELD.W', 'WFE.W', 'WFI.W', 'SEV.W', 'NOP.W', 'DBG', 'STREX', 'STREXB', 'STREXH', 'LDREX',
          'LDREXB', 'LDREXH'}

class Vec:
    """State before: r[0..14], xpsr flags, sys = [control, primask, basepri, faultmask, other sp, ipsr]."""
    def __init__(self, form, prof, rom, pc, code, steps, r, flags, sys=None, mem=None):
        self.form, self.prof, self.rom, self.pc, self.code, self.steps = form, prof, rom, pc, code, steps
        self.r, self.flags, self.sys, self.mem = r, flags, sys or [0] * 6, mem or {}
    def line(self, out):
        """`out`: (kind, 15 registers, pc, xpsr, sys, changed bytes)."""
        kind, r, pc, x, sys, mem = out
        v = [self.rom, self.steps, self.pc, len(self.code), *self.code, *self.r, self.flags, *self.sys,
             kind, *r, pc, x, *sys, len(mem)]
        for a, b in sorted(mem.items()): v += [a, b]
        v.append(len(self.mem))
        for a, b in sorted(self.mem.items()): v += [a, b]
        return ' '.join([self.form, self.prof, *(f'{x:x}' for x in v)])

def halves(w, width): return [w] if width == 16 else [w >> 16, w & 0xFFFF]

def val(g): return g.choice(EDGE) if g.random() < .6 else g.getrandbits(32) if g.random() < .7 else g.getrandbits(8)

def access(i, w, pc, r):
    """(base register or None, offset, bytes, alignment, loads PC) of a memory form, or None."""
    fam = i.split('_')[0].split('.')[0]
    size = lambda s: 1 if 'B' in s[3:] else 2 if 'H' in s[3:] else 4
    if i.startswith('PL'): return None
    if w < 0x10000:
        n, m = bits(w, 5, 3), bits(w, 8, 6)
        if i in ('PUSH', 'POP'):
            c = 4 * ones(w & 0x1FF); return 13, -c if i == 'PUSH' else 0, c, 4, i == 'POP' and w >> 8 & 1
        if i in ('STM', 'LDM'): return bits(w, 10, 8), 0, 4 * ones(w & 0xFF), 4, 0
        if fam[:3] not in ('LDR', 'STR'): return None
        k = size(fam)
        if i.endswith('_reg'): return n, None if n == m else r[m], k, k, 0
        if i.endswith('_imm5'): return n, bits(w, 10, 6) * k, k, k, 0
        if i.endswith('_sp'): return 13, (w & 0xFF) * 4, 4, 4, 0
        return None
    n, t = bits(w, 19, 16), bits(w, 15, 12)
    if i in ('TBB', 'TBH'):
        s = i == 'TBH'
        return None if n == 15 else (n, None if n == w & 15 else r[w & 15] << s, 1 + s, 1 + s, 0)
    if i in ('STM.W', 'LDM.W', 'STMDB', 'LDMDB'):
        c = 4 * ones(w & 0xFFFF); return n, -c if 'DB' in i else 0, c, 4, w >> 15 & 1 if i[0] == 'L' else 0
    if fam in ('LDRD', 'STRD'):
        if n == 15: return None
        o = (w & 0xFF) * 4 * (1 if w >> 23 & 1 else -1); return n, o if w >> 24 & 1 else 0, 8, 4, 0
    if fam in ('LDREX', 'STREX'): return n, (w & 0xFF) * 4, 4, 4, 0
    if fam in ('LDREXB', 'STREXB'): return n, 0, 1, 1, 0
    if fam in ('LDREXH', 'STREXH'): return n, 0, 2, 2, 0
    if fam[:3] in ('LDR', 'STR'):
        if n == 15: return None
        k = size(fam); pcl = int(fam == 'LDR' and t == 15)
        if i.endswith('imm12'): o = w & 0xFFF
        elif i.endswith('reg.W'): o = None if n == w & 15 else r[w & 15] << bits(w, 5, 4)
        elif fam.endswith('T') : o = w & 0xFF
        else: o = 0 if not w >> 10 & 1 else (w & 0xFF) * (1 if w >> 9 & 1 else -1)
        return n, o, k, k, pcl
    return None

STRICT = {'PUSH', 'POP', 'STM', 'LDM', 'STM.W', 'LDM.W', 'STMDB', 'LDMDB', 'LDRD_imm', 'STRD_imm', 'STREX', 'STREXB',
          'STREXH', 'LDREX', 'LDREXB', 'LDREXH'}

def target(g, size, align, unaligned, inside):
    x = g.random() * (.7 if inside else 1)
    if x < .70 or size > 64: a = RAM + (g.randrange(0x100, 0xE00) if inside else g.randrange(0, RSIZE - size + 1))
    elif x < .80: a = RAM
    elif x < .90: a = RAM + RSIZE - size
    elif x < .94: a = RAM + RSIZE - size + g.randrange(1, size + 5)         # over the end
    elif x < .98: a = ROM + g.randrange(0, 0x1000 - size + 1)
    else: a = g.getrandbits(32)
    if not unaligned or g.random() < .6: a -= a % align
    elif g.random() < .5: a |= 1
    return a & M32

def draw(g, f):
    """A legal word of form `f`."""
    while True:
        m, v = g.choice(f['pairs']); full = (1 << f['width']) - 1
        w = v | g.getrandbits(f['width']) & ~m & full
        if f['width'] == 32 and '_imm' in f['id'] and m & 0x04008000 == 0x8000 and g.random() < .5: w &= ~0x04007000
        yield w

def make(g, p, f, rom=ROM, unaligned=None, it=False, inside=False):
    """A vector for form `f` without its outcome. `unaligned`: None for what Unicorn models. `it`: inside an IT
    block, which Unicorn's instruction count does not handle. `inside`: accesses and the stack stay in RAM."""
    i, v6 = f['id'], p.name == 'v6m'
    for w in draw(g, f):
        if p.owner(w, f['width']) is not f or not p.legal(w, f['width']): continue
        pc = rom + 0x800 + g.randrange(0, 32) * 2
        r = [val(g) for _ in range(15)]
        r[13] = (RAM + g.randrange(0x200, 0xE00)) & ~3 if inside or g.random() < .7 else val(g) & ~3
        for k in range(15):
            if k != 13 and g.random() < .1: r[k] = r[g.randrange(15)]
        flags = g.getrandbits(4) << 28 | (0 if v6 else g.getrandbits(1) << 27)
        if i in ('BX', 'BLX') and bits(w, 6, 3) != 15 and g.random() < .85:
            m = bits(w, 6, 3)
            if m != 13: r[m] = rom + g.randrange(0, 0x800) * 2 + 1 if g.random() < .5 else r[m] & 0xEFFFFFFF | 1
        if i in ('CBZ', 'CBNZ') and g.random() < .5: r[w & 7] = 0
        if i in ('TBB', 'TBH') or i.endswith('_reg.W') and access(i, w, pc, r) or i[-4:] == '_reg' and w >> 12 == 5:
            m = w & 15 if w > 0xFFFF else bits(w, 8, 6)
            if m != 13: r[m] = g.choice([0, 4, 8, g.randrange(0, 256) * 4, M32 & -4 * g.randrange(1, 64), g.getrandbits(32) & ~3])
            if m != 13 and unaligned is not False and not v6 and g.random() < .2: r[m] += g.randrange(4)
            r[m] &= M32
        if i == 'LDRD_lit' and pc & 2: pc += 2
        a = access(i, w, pc, r)
        if a:
            n, off, size, align, pcl = a
            una = (not v6 and i not in STRICT) if unaligned is None else unaligned
            t = target(g, size, align if not pcl else 4, una and not pcl, inside)
            b = t // 2 if off is None else (t - off) & M32
            if off is None and i.endswith('_reg.W'):
                q = 1 + (1 << bits(w, 5, 4)); b = t // q
                if not una and b * q % align: continue
            if off is None and i in ('TBB', 'TBH'):
                q = 2 if i == 'TBB' else 3; b = t // q
                if not una and b * q % align: continue
            if off is None and w < 0x10000 and b * 2 % align: b &= ~3
            if n == 13: b &= ~3
            r[n] = b
            if pcl and w > 0xFFFF and i not in STRICT:       # the address must be a multiple of 4
                a2 = access(i, w, pc, r); o = r[n] * (1 << bits(w, 5, 4)) if a2[1] is None else a2[1]
                if (r[n] + o) & 3: continue
        elif w > 0xFFFF and i.startswith('LDR') and 'lit' in i and i != 'LDRD_lit':
            o = (w & 0xFFF) * (1 if w >> 23 & 1 else -1); ea = (pc + 4 & ~3) + o
            if w >> 12 & 15 == 15 and i == 'LDR_lit.W' and o & 3: continue
            if v6 or unaligned is False and ea % 4: continue
            if not rom <= ea <= rom + 0xFFC and (inside or g.random() < .9): continue
        code, steps, ex = halves(w, f['width']), 1, i.split('_')[0]
        last = i in LAST or bool(a and a[4]) or i == 'LDR_lit.W' and w >> 12 & 15 == 15 or \
            i in ('MOV_reg', 'ADD_reg_high') and w & 0x87 == 0x87
        if i == 'IT':
            k = 4 - (w & -w).bit_length() + 1
            code += [g.choice([0x3000 | g.randrange(8) << 8 | g.randrange(256), 0x4000 | g.getrandbits(6), 0x4080 | g.getrandbits(6),
                     0x4600 | g.getrandbits(6), 0x4280 | g.getrandbits(6), 0x4340 | g.getrandbits(6), 0x43C0 | g.getrandbits(6)]) for _ in range(k)]
            steps = 1 + g.randrange(k + 1)
        elif i[:5] == 'STREX' and g.random() < .7:            # a matching LDREX before it, and sometimes CLREX
            n = bits(w, 19, 16)
            rt = g.choice([x for x in range(13) if x not in (n, bits(w, 15, 12))])
            code = {'STREX': [0xE850 | n, rt << 12 | 0xF00 | w & 0xFF], 'STREXB': [0xE8D0 | n, rt << 12 | 0xF4F],
                    'STREXH': [0xE8D0 | n, rt << 12 | 0xF5F]}[i] + ([0xF3BF, 0x8F2F] if g.random() < .2 else []) + code
            steps = len(code) // 2
        elif it:
            if i == 'LSL_imm' and w >> 6 == 0: continue
            c = g.randrange(14)                              # ITSTATE before the instruction, as the only state
            t = c << 4 | (8 if last or g.random() < .5 else g.randrange(1, 16))
            flags |= (t & 3) << 25 | (t >> 2) << 10
        return Vec(i, p.name, rom, pc, code, steps, r, flags)

# --- Unicorn ---------------------------------------------------------------------------------------------------

class Uni:
    def __init__(self, prof):
        import unicorn, unicorn.arm_const as A
        self.u, self.A = unicorn, A
        self.uc = uc = unicorn.Uc(unicorn.UC_ARCH_ARM, unicorn.UC_MODE_THUMB | unicorn.UC_MODE_MCLASS)
        uc.ctl_set_cpu_model(A.UC_CPU_ARM_CORTEX_M0 if prof == 'v6m' else A.UC_CPU_ARM_CORTEX_M3)
        uc.mem_map(ROM, 0x1000, unicorn.UC_PROT_READ | unicorn.UC_PROT_EXEC)
        uc.mem_map(RAM, RSIZE, unicorn.UC_PROT_READ | unicorn.UC_PROT_WRITE)
        self.R = [getattr(A, f'UC_ARM_REG_R{i}') for i in range(13)] + [A.UC_ARM_REG_SP, A.UC_ARM_REG_LR]
        uc.hook_add(unicorn.UC_HOOK_INTR, self.intr)
        self.rompat = rompat(ROM); self.v6 = prof == 'v6m'
    def intr(self, uc, no, _): self.no = no; uc.emu_stop()
    def run(self, v):
        uc, A, u = self.uc, self.A, self.u
        rom = bytearray(self.rompat); o = v.pc - ROM
        rom[o:o + 2 * len(v.code)] = b''.join(h.to_bytes(2, 'little') for h in v.code)
        uc.mem_write(ROM, bytes(rom)); uc.mem_write(RAM, RAMPAT); uc.ctl_remove_cache(ROM, ROM + 0x1000)
        for k, x in zip(self.R, v.r): uc.reg_write(k, x)
        uc.reg_write(A.UC_ARM_REG_XPSR, v.flags | 1 << 24)
        self.no = None; kind = 0
        try: uc.emu_start(v.pc | 1, 0xFFFFFFFE, count=v.steps)
        except u.UcError as e:
            if e.errno not in (u.UC_ERR_FETCH_UNMAPPED, u.UC_ERR_FETCH_PROT): kind = 1
        x = uc.reg_read(A.UC_ARM_REG_XPSR)
        if self.no == 8: return None                         # Unicorn takes 0xFxxxxxxx for an exception return
        if self.no not in (None, 3) or not x >> 24 & 1: kind = 1
        if kind: return 1, [0] * 15, 0, 0, [0] * 6, {}
        after = uc.mem_read(RAM, RSIZE)
        mem = {RAM + k: after[k] for k in range(RSIZE) if after[k] != RAMPAT[k]} if after != RAMPAT else {}
        return 0, [uc.reg_read(k) for k in self.R], uc.reg_read(A.UC_ARM_REG_PC) & ~1, x & 0xFE00FC00 | 1 << 24, [0] * 6, mem

def main():
    a = argparse.ArgumentParser(); a.add_argument('out'); a.add_argument('--count', type=int, default=64)
    a.add_argument('--seed', default='thumb-1'); a.add_argument('--form'); a.add_argument('--no-qemu', action='store_true')
    o = a.parse_args(); n = 0
    with open(o.out, 'w') as out:
        for name in ('v6m', 'v7m'):
            p, uni = Profile(name), Uni(name)
            for f in p.forms:
                if f['id'] in SYSTEM or o.form and f['id'] != o.form: continue
                g = random.Random(f'{o.seed}:{name}:{f["id"]}')
                k = 0
                while k < o.count:
                    v = make(g, p, f); r = uni.run(v)
                    # Unicorn's old core lets SP keep bits 1:0; qemu serves those cases
                    if r is None or r[1][13] & 3: continue
                    out.write(v.line(r) + '\n'); n += 1; k += 1
        if not o.no_qemu:
            import qemu
            n += qemu.generate(out, o.seed, o.count, o.form)
    print(n, 'vectors')

if __name__ == '__main__': main()

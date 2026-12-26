"""Vectors from qemu-system-arm (Cortex-M3 on mps2-an385, Cortex-M0 on microbit) by single steps over its debug port."""
import random
from forms import Profile, bits
from gdb import Gdb
from vectors import RAM, RSIZE, RAMPAT, NOIT, SYSTEM, Vec, make, pat, rompat, val

SCRATCH, FRAME = 0x1800, 0x20002000        # outside the 4 KB of ROM and RAM that the vectors see
XPSR, MSP, PSP, PRIMASK, CONTROL, BASEPRI, FAULTMASK = range(25, 32)
SYSM = {MSP: 8, PSP: 9, PRIMASK: 16, BASEPRI: 17, FAULTMASK: 19, CONTROL: 20}
class Qemu:
    def __init__(self, prof): self.prof = prof; self.start()
    def start(self):
        prof = self.prof; self.g = g = Gdb('microbit' if prof == 'v6m' else 'mps2-an385'); self.v6 = prof == 'v6m'
        self.rom = rompat(0)
        for a in range(0, 0x1000, 0x400): g.write(a, self.rom[a:a + 0x400])
        code = b''.join(bytes([0x80, 0xF3, k, 0x88]) for k in SYSM.values()) + b'\x00\xdf' + b'\x70\x47' + b'\xbf\xf3\x2f\x8f' + b'\x01\x60'
        g.write(SCRATCH, code); self.at = {r: SCRATCH + 4 * i for i, r in enumerate(SYSM)}
        self.svc = SCRATCH + 4 * len(SYSM); self.bx = self.svc + 2; self.clrex = self.svc + 4; self.str = self.svc + 8
        self.ram(RAMPAT)
    def ram(self, b):
        for a in range(0, RSIZE, 0x400): self.g.write(RAM + a, b[a:a + 0x400])
    def go(self, pc): self.g.setreg(15, pc); self.g.step()
    def poke(self, a, v):
        """The debug port does not write to device registers, so a store instruction does."""
        self.g.setreg(0, a); self.g.setreg(1, v); self.go(self.str)
    def msr(self, r, v):
        self.g.setreg(0, v); self.go(self.at[r])
        assert self.g.reg(r) == v, (r, v, self.g.reg(r))
    def clean(self):
        try: self.back()
        except AssertionError: self.g.close(); self.start()       # for example unprivileged with FAULTMASK set
    def back(self):
        """Back to privileged Thread mode on MSP with no masks."""
        g = self.g; g.setreg(XPSR, 1 << 24)
        if not g.reg(XPSR) & 0x1FF:
            if not g.reg(CONTROL) & 1:
                self.masks()
                if g.reg(CONTROL): self.msr(CONTROL, 0)
                return
            g.setreg(13, FRAME); self.go(self.svc); assert g.reg(XPSR) & 0x1FF
        self.masks()
        if g.reg(CONTROL): self.msr(CONTROL, 0)
        g.write(FRAME, bytes(24) + (0x200).to_bytes(4, 'little') + (1 << 24).to_bytes(4, 'little'))
        g.setreg(13, FRAME); g.setreg(14, 0xFFFFFFF9); self.go(self.bx)
        assert g.reg(XPSR) & 0x1FF == 0 and g.reg(CONTROL) == 0, hex(g.reg(XPSR))
        if not self.v6: self.poke(0xE000ED28, 0xFFFFFFFF)
    def masks(self):
        for r in (FAULTMASK, BASEPRI, PRIMASK):
            if not (self.v6 and r != PRIMASK) and self.g.reg(r): self.msr(r, 0)
    def run(self, v):
        """Outcome of a vector, or None where the emulator went to an exception the model does not have."""
        g = self.g; self.clean(); ctl, pri, base, fm, other, ipsr = v.sys
        if ipsr: g.setreg(13, FRAME); self.go(self.svc)
        if ctl & 2 or g.reg(PSP) != other:
            self.msr(MSP if ctl & 2 else PSP, other)
            if ctl & 2: self.msr(PSP, v.r[13])
        if pri: self.msr(PRIMASK, 1)
        if base: self.msr(BASEPRI, base)
        wfi = v.form.startswith('WFI')                # an enabled, pending interrupt under PRIMASK lets it finish
        if wfi: self.poke(0xE000E100, 1); self.poke(0xE000E200, 1)
        if ctl: self.msr(CONTROL, ctl)               # may give up the privilege for the next line
        if fm: self.msr(FAULTMASK, 1)
        if not self.v6: self.go(self.clrex)
        code = b''.join(h.to_bytes(2, 'little') for h in v.code); g.write(v.pc, code)
        before = bytearray(RAMPAT)
        for a, b in v.mem.items(): before[a - RAM] = b
        if v.mem: self.ram(bytes(before))
        for i, x in enumerate(v.r): g.setreg(i, x)
        g.setreg(15, v.pc); g.setreg(XPSR, v.flags | 1 << 24)
        # a step over YIELD or WFE also runs the next instruction, so a NOP follows and the model takes two steps
        for _ in range(getattr(v, 'qsteps', v.steps)):
            g.step(); x = g.reg(XPSR)
            if x & 0x1FF not in (ipsr, 0) or x & 0x1FF and not ipsr: break
            if not x >> 24 & 1: break
        r = [g.reg(i) for i in range(15)]; pc = g.reg(15)
        sys = [g.reg(CONTROL), g.reg(PRIMASK), 0 if self.v6 else g.reg(BASEPRI), 0 if self.v6 else g.reg(FAULTMASK)]
        sys += [g.reg(MSP) if sys[0] & 2 and not x & 0x1FF else g.reg(PSP), x & 0x1FF]
        after = g.read(RAM, 0x800) + g.read(RAM + 0x800, 0x800)
        mem = {RAM + k: after[k] for k in range(RSIZE) if after[k] != before[k]}
        g.write(v.pc, self.rom[v.pc:v.pc + len(code)])
        if after != RAMPAT: self.ram(RAMPAT)
        if self.v6: x &= ~(1 << 27)                 # ARMv6-M has no Q flag, but qemu keeps one
        if wfi: self.poke(0xE000E280, 1); self.poke(0xE000E180, 1)
        if hasattr(v, 'qsteps') and pc == v.pc + 2 * len(v.code) - 2: v.steps = 1       # it did not yield
        out = lambda k: (k, r, pc, x & 0xFE00FC00 | 1 << 24 | x & 0x1FF, sys, mem)
        e = x & 0x1FF
        if e == 11 and ipsr != 11: return out(5)
        if e == 3 or not x >> 24 & 1:
            zero = lambda k, *a: (k, [*a] + [0] * (15 - len(a)), 0, 0, [0] * 6, {})
            if e == 3 and v.form == 'BKPT':                          # a hard fault without a fault status
                assert self.v6 or not any(g.read(0xE000ED28, 4))
                return zero(3, v.code[-1] & 255, int.from_bytes(after[r[13] + 24 - RAM:][:4], 'little') + 2)
            if e == 3 and v.form in ('UDF', 'UDF.W'):
                assert self.v6 or int.from_bytes(g.read(0xE000ED28, 4), 'little') >> 16 & 1
                w = v.code; return zero(4, w[-1] & 255 if v.form == 'UDF' else (w[-2] & 15) << 12 | w[-1] & 4095)
            if e == 3 and not self.v6: assert not int.from_bytes(g.read(0xE000ED28, 4), 'little') >> 16 & 1, v.line(out(1))
            return zero(1)
        return out(0)

def with_state(g, v, v6):
    """Random system registers for CPS, MRS and MSR."""
    handler = 11 if g.random() < .3 else 0
    ctl = (0 if v6 else g.getrandbits(1) if g.random() < .6 else 0) | (0 if handler else g.getrandbits(1) << 1)
    b = 0 if v6 or g.random() < .5 else g.randrange(1, 256) & 0xFF
    f = 0 if v6 or ctl & 1 and not handler else int(g.random() < .3)
    v.sys = [ctl, g.getrandbits(1), b, f, RAM + g.randrange(0x40, 0x380) * 4, handler]
    return v

def returns(g, p, k):
    """BX LR (or a load of the PC) with an EXC_RETURN value, from the SVCall handler."""
    psp = g.random() < .5; pad = g.getrandbits(1); v6 = p.name == 'v6m'
    r = [val(g) for _ in range(13)]; msp, other = (RAM + g.randrange(0x40, 0x300) * 4 for _ in range(2))
    x = g.getrandbits(4) << 28 | 1 << 24 | pad << 9
    if not v6:
        x |= g.getrandbits(1) << 27
        if g.random() < .5: t = g.randrange(14) << 4 | g.randrange(1, 16); x |= (t & 3) << 25 | (t >> 2) << 10
    ret = 0xFFFFFFFD if psp else 0xFFFFFFF9
    if g.random() < .1: ret = 0xFFFFFFF1                     # nothing to return to
    code, sp = [0x4770], msp
    if k % 2: code = [0xBD00]; sp = msp + 4
    if k % 4 == 3: code = [0xBD30]; sp = msp + 12
    fp = other if ret == 0xFFFFFFFD else sp
    if abs(fp - msp) < 64 and fp != sp: return None
    frame = [val(g) for _ in range(6)] + [2 * g.randrange(0x80, 0x700), x]
    mem = {}
    for i, w in enumerate(frame):
        for j in range(4): mem[fp + 4 * i + j] = w >> 8 * j & 255
    if k % 2:
        for j in range(4): mem[sp - 4 + j] = ret >> 8 * j & 255
    r += [msp, ret if k % 2 == 0 else val(g)]
    return Vec('exception_return', p.name, 0, 0x800 + 2 * g.randrange(32), code, 1, r, g.getrandbits(4) << 28,
               [0, 0, 0, 0, other, 11], mem)

def generate(out, seed, count, only=None):
    n = 0
    for name in ('v6m', 'v7m'):
        p, q = Profile(name), Qemu(name)
        def emit(v):
            nonlocal n
            r = q.run(v)
            if r is not None: out.write(v.line(r) + '\n'); n += 1
            return r is not None
        for f in p.forms:
            i = f['id']
            if only and i != only: continue
            g = random.Random(f'{seed}:qemu:{name}:{i}'); system = i in SYSTEM; strex = i.startswith('STREX')
            # qemu lets an unaligned STREX without an open monitor fail instead of fault, so it gets aligned ones
            jobs = [(False, not strex)] * count if system else []
            if name == 'v7m' and i not in NOIT and i != 'BKPT': jobs += [(True, False if strex else None)] * (count // 4)
            if not system: jobs += [(False, name == 'v6m' or None)] * (count // 8)       # unaligned accesses fault or not
            for it, una in jobs:
                v = make(g, p, f, 0, una, it, True)
                if i in ('CPSIE', 'CPSID', 'MRS', 'MSR'): v = with_state(g, v, name == 'v6m')
                elif i in ('WFI', 'WFI.W'): v.sys = [0, 1, 0, 0, 0, 0]
                elif i.split('.')[0] in ('YIELD', 'WFE'): v.code += [0xBF00]; v.steps = 2; v.qsteps = 1
                emit(v)
        if not only or only == 'exception_return':
            g = random.Random(f'{seed}:qemu:{name}:return'); k = 0
            while k < count:
                v = returns(g, p, k)
                if v and emit(v): k += 1
        q.g.close()
    return n

if __name__ == '__main__':
    import sys
    with open(sys.argv[1], 'w') as o: print(generate(o, 'thumb-1', int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else None), 'vectors')

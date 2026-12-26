"""The calls of the frozen samples: argument placement by the AAPCS and a reference run in Unicorn.
Written from the AAPCS text, without looking at CortexM/Machine/Aapcs.lean, so that the two check each other."""
import random, struct
from unicorn import Uc, UcError, UC_ARCH_ARM, UC_MODE_THUMB, UC_MODE_MCLASS, UC_PROT_ALL, UC_PROT_READ, UC_PROT_EXEC
from unicorn.arm_const import *
from common import WIDTH

STACK = 8192          # bytes below SP that a call may use
RET = 0x00001000      # return address, outside every image
RAM = (0x20020000, 0x20000)   # stack and regions
TIMEOUT = 20_000_000  # microseconds for one call
REGS = [UC_ARM_REG_R0, UC_ARM_REG_R1, UC_ARM_REG_R2, UC_ARM_REG_R3, UC_ARM_REG_R4, UC_ARM_REG_R5, UC_ARM_REG_R6, UC_ARM_REG_R7,
        UC_ARM_REG_R8, UC_ARM_REG_R9, UC_ARM_REG_R10, UC_ARM_REG_R11, UC_ARM_REG_R12, UC_ARM_REG_SP, UC_ARM_REG_LR]
MODEL = {'armv6m': UC_CPU_ARM_CORTEX_M0, 'armv7m': UC_CPU_ARM_CORTEX_M3}


def junk(a):
    """What memory holds before the call where nothing else is placed."""
    return (a * 73 + (a >> 8) * 151 + 41) & 0xff


class Call:
    """One call: `index`-th sample at addresses drawn from a fixed seed."""
    def __init__(self, fid, index, params, sample):
        rng = random.Random(f'cortexm-call:{fid}:{index}')
        self.params, (self.scalars, self.regions) = params, sample
        # regions in random order with random gaps at any alignment, below the stack or above it
        self.addr = [0] * len(self.regions)
        a = RAM[0] + rng.randrange(1, 64)
        order = list(range(len(self.regions))); rng.shuffle(order)
        for k in order:
            self.addr[k] = a
            a += len(self.regions[k]) + rng.randrange(1, 24)
        self.sp = (a + STACK + rng.randrange(64) + 7) & ~7
        self.regs = [rng.getrandbits(32) for _ in range(13)] + [self.sp, RET | 1]
        self.before = list(self.regs)  # without the arguments
        self.nzcv = rng.getrandbits(4)
        core, self.stack = 0, b''
        si, ri = iter(self.scalars), iter(self.addr)
        def word(v):
            nonlocal core
            if core < 4:
                self.regs[core] = v; core += 1
            else:
                self.stack += struct.pack('<I', v)
        for p in params:
            if p['kind'] == 'region':
                word(next(ri)); continue
            n, v = WIDTH[p['kind']], next(si)
            if n == 8:
                if core < 4:
                    core = core + 1 & ~1
                elif len(self.stack) % 8:
                    self.stack += bytes(junk(self.sp + len(self.stack) + j) for j in range(4))
                word(v & 0xffffffff); word(v >> 32)
            else:
                if p['kind'][0] == 'i' and v >> (8 * n - 1) & 1:
                    v |= -1 << 8 * n
                word(v & 0xffffffff)

    def windows(self, data):
        """Every range that the call may write, in a fixed order: regions, stack with arguments, image data."""
        return [(a, len(r)) for a, r in zip(self.addr, self.regions)] + \
               [(self.sp - STACK, STACK + len(self.stack))] + [(r['addr'], r['size']) for r in data]


class Reference:
    """Unicorn with the segments of the ELF, without hooks. In Unicorn 2.1.4 a hook that fires inside an IT block
    leaves a stale ITSTATE behind, and the block after the next branch is then executed conditionally. The fine
    check of what a call touches is thus left to the model, whose memory map holds only the ranges of the call."""
    def __init__(self, profile, segs, ranges, entry):
        self.uc, self.entry = Uc(UC_ARCH_ARM, UC_MODE_THUMB | UC_MODE_MCLASS), entry
        self.uc.ctl_set_cpu_model(MODEL[profile])
        self.segs, self.data = segs, [r for r in ranges if r['writable']]
        for a, n, _, flags, *_ in segs:
            self.uc.mem_map(a & ~0xfff, (a + n - (a & ~0xfff) + 0xfff) & ~0xfff, UC_PROT_ALL if flags & 2 else UC_PROT_READ | UC_PROT_EXEC)
        self.uc.mem_map(RAM[0], RAM[1], UC_PROT_ALL)
        self.uc.mem_map(RET & ~0xfff, 0x1000, UC_PROT_READ | UC_PROT_EXEC)
        self.fill = bytes(junk(a) for a in range(RAM[0], RAM[0] + RAM[1]))
        for a, _, data, *_ in segs:
            self.uc.mem_write(a, data)

    def run(self, call):
        uc, bad = self.uc, None
        for a, _, data, flags, *_ in self.segs:
            if flags & 2:
                uc.mem_write(a, data)
        uc.mem_write(RAM[0], self.fill)
        for a, r in zip(call.addr, call.regions):
            uc.mem_write(a, bytes(r))
        uc.mem_write(call.sp, call.stack)
        uc.reg_write(UC_ARM_REG_CONTROL, 0)
        for r, v in zip(REGS, call.regs):
            uc.reg_write(r, v)
        uc.reg_write(UC_ARM_REG_XPSR, call.nzcv << 28 | 1 << 24)
        try:
            uc.emu_start(self.entry | 1, RET, timeout=TIMEOUT)
        except UcError as e:
            bad = f'trap: {e}'
        pc = uc.reg_read(UC_ARM_REG_PC)
        if not bad and pc != RET:
            bad = f'did not return: stopped at {pc:#x}'
        return {'exit': bad or 'return', 'regs': [uc.reg_read(r) for r in REGS], 'nzcv': uc.reg_read(UC_ARM_REG_XPSR) >> 28,
                'mem': [bytes(uc.mem_read(a, n)) if n else b'' for a, n in call.windows(self.data)], 'rest': self.rest(call)}

    def rest(self, call):
        """Is all other memory as before the call?"""
        now = bytearray(self.uc.mem_read(*RAM))
        for a, n in call.windows([]):
            now[a - RAM[0]:a - RAM[0] + n] = self.fill[a - RAM[0]:a - RAM[0] + n]
        if now != self.fill:
            return False
        for a, n, data, flags, *_ in self.segs:
            if not flags & 2:
                continue
            now, was = bytearray(self.uc.mem_read(a, n)), bytearray(data)
            for r in self.data:
                if a <= r['addr'] < a + n:
                    k = slice(r['addr'] - a, r['addr'] - a + r['size'])
                    now[k] = was[k]
            if now != was:
                return False
        return True

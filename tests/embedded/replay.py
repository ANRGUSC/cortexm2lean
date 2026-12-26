#!/usr/bin/env python3
"""The board programs and echo in the Lean model against Unicorn, and the SysTick program in qemu's STM32F405.
usage: replay.py BOARD_BINARY [--samples PROGRAMS_DIR] [--full] [--qemu] [--json FILE]

The observation is the order, size, address and value of all peripheral writes and exception entries,
and the word s_ticks for systick. Unicorn has no interrupt controller, so this script does exception
entry and return there. It counts an IT instruction and the one it guards as one instruction, so its
exceptions come a little later than in the model. The observation does not depend on that.
qemu has the real path: the image starts by itself, and the machine's own SysTick and NVIC interrupt it.
Its SRAM ends at 0x20020000, so there the first word of the image (the initial SP) is changed to that.

By default inputs are made here, and a delay of blinky is 50 turns instead of 999999, in both machines.
--full uses the unchanged image. --samples takes the inputs from samples.py in programs/development/CD1
and CD2 of a folder that is not public."""
import argparse, importlib.util, json, pathlib, random, re, struct, subprocess as sp, sys, tempfile, time
from unicorn import *
from unicorn.arm_const import *

ROOT = pathlib.Path(__file__).resolve().parents[2]
READS = {'blinky': [0x40023830, 0x40020400, 0x40020400], 'systick': [0x40023830, 0x40023844, 0x40020400, 0x40020400]}
LOW = [UC_ARM_REG_R0, UC_ARM_REG_R1, UC_ARM_REG_R2, UC_ARM_REG_R3, UC_ARM_REG_R12, UC_ARM_REG_LR]
FLASH, RAM, RSIZE = 0x08000000, 0x20000000, 0x30000


def flash(name):
    b = (ROOT / f'examples/stm32/{name}/{name}.elf').read_bytes(); out = bytearray(0x1000)
    ph, n = struct.unpack_from('<I', b, 28)[0], struct.unpack_from('<H', b, 44)[0]
    for k in range(n):
        t, off, _, pa, fs, *_ = struct.unpack_from('<8I', b, ph + 32 * k)
        if t == 1 and fs: out[pa - FLASH:pa - FLASH + fs] = b[off:off + fs]
    return out


class Board:
    def __init__(self, name, image, regs, rng, limit=None):
        self.uc = uc = Uc(UC_ARCH_ARM, UC_MODE_THUMB | UC_MODE_MCLASS)
        uc.ctl_set_cpu_model(UC_CPU_ARM_CORTEX_M0 if name == 'blinky' else UC_CPU_ARM_CORTEX_M3)
        self.addr, self.regs, self.reads, self.events, self.limit, self.bad = READS[name], regs, 0, [], limit, None
        for base in (0, FLASH): uc.mem_map(base, 0x200000, UC_PROT_READ | UC_PROT_EXEC); uc.mem_write(base, bytes(image))
        uc.mem_map(RAM, RSIZE); uc.mem_write(RAM, rng.randbytes(RSIZE))
        for base, size in ((0x40000000, 0x20000000), (0xE000E000, 0x1000)): uc.mmio_map(base, size, self.rd, base, self.wr, base)
        sp0, self.pc = struct.unpack('<II', uc.mem_read(0, 8))
        for r in LOW: uc.reg_write(r, rng.getrandbits(32))
        uc.reg_write(UC_ARM_REG_SP, sp0)
    def rd(self, uc, off, size, base):
        if self.reads >= len(self.addr) or base + off != self.addr[self.reads] or size != 4:
            self.bad = f'read of {base + off:x}'; uc.emu_stop(); return 0
        self.reads += 1; return self.regs[self.reads - 1]
    def wr(self, uc, off, size, val, base):
        if self.limit is not None and len(self.events) >= self.limit: return
        self.events.append((size, base + off, val))
        if len(self.events) == self.limit: uc.emu_stop()
    def go(self, n=0):
        self.uc.emu_start(self.pc | 1, 0xFFFFFFFE, count=n); self.pc = self.uc.reg_read(UC_ARM_REG_PC)
        if self.bad: raise RuntimeError(self.bad)
    def exception(self, num):
        """ARMv7-M ARM B1.5.6 and B1.5.8 for Thread mode on the main stack."""
        uc = self.uc; s = uc.reg_read(UC_ARM_REG_SP); x = uc.reg_read(UC_ARM_REG_XPSR); pad = s >> 2 & 1; f = (s - 32) & ~7
        uc.mem_write(f, struct.pack('<8I', *(uc.reg_read(r) for r in LOW), self.pc & ~1, x & ~0x200 | pad << 9))
        uc.reg_write(UC_ARM_REG_SP, f); uc.reg_write(UC_ARM_REG_LR, 0xFFFFFFF9); uc.reg_write(UC_ARM_REG_XPSR, 1 << 24)
        self.events.append((0, num, 0))
        try: uc.emu_start(struct.unpack('<I', uc.mem_read(4 * num, 4))[0], 0xFFFFFFF8, count=1000)
        except UcError: pass
        if uc.reg_read(UC_ARM_REG_PC) & ~1 != 0xFFFFFFF8 or uc.reg_read(UC_ARM_REG_SP) != f: raise RuntimeError('no return')
        *v, self.pc, x = struct.unpack('<8I', uc.mem_read(f, 32))
        for r, w in zip(LOW, v): uc.reg_write(r, w)
        uc.reg_write(UC_ARM_REG_SP, f + 32 + (x >> 9 & 1) * 4); uc.reg_write(UC_ARM_REG_XPSR, x & ~0x200)


def unicorn(name, inp, delay, rng):
    img = flash(name)
    if name == 'blinky':
        if delay: img[0x210:0x214] = struct.pack('<I', delay)
        b = Board(name, img, inp[0], rng, inp[1])
        if inp[1]: b.go()
        return b.events, None
    regs, gaps, tail = inp; b = Board(name, img, regs, rng)
    while not b.events or b.events[-1][1] != 0xE000E010: b.go(1)
    for g in gaps: b.go(g); b.exception(15)
    b.go(tail); return b.events, struct.unpack('<I', b.uc.mem_read(0x20000004, 4))[0]


def echo(prof, words, rng):
    """The echo image in Unicorn, with the strings in its mailbox. Returns status, output and error output."""
    b = (ROOT / f'examples/programs/echo/echo.{prof}.elf').read_bytes(); uc = Uc(UC_ARCH_ARM, UC_MODE_THUMB | UC_MODE_MCLASS)
    uc.ctl_set_cpu_model(UC_CPU_ARM_CORTEX_M0 if prof == 'v6m' else UC_CPU_ARM_CORTEX_M3)
    uc.mem_map(0, 0x1000, UC_PROT_READ | UC_PROT_EXEC); uc.mem_map(RAM, 0x40000); uc.mem_write(RAM, rng.randbytes(0x40000))
    ph, n = struct.unpack_from('<I', b, 28)[0], struct.unpack_from('<H', b, 44)[0]
    for k in range(n):
        t, off, _, pa, fs, *_ = struct.unpack_from('<8I', b, ph + 32 * k)
        if t == 1 and fs: uc.mem_write(pa, b[off:off + fs])
    uc.mem_write(0x20020000, struct.pack('<I', len(words))); uc.mem_write(0x20020008, b''.join(w + b'\0' for w in words))
    sp0, pc = struct.unpack('<II', uc.mem_read(0, 8)); uc.reg_write(UC_ARM_REG_SP, sp0)
    uc.hook_add(UC_HOOK_MEM_WRITE, lambda u, t, a, n, v, d: u.emu_stop() if v == 1 else None, begin=0x20021000, end=0x20021003)
    uc.emu_start(pc, 0xFFFFFFFE, count=1000000)
    code, n1, n2 = struct.unpack('<III', uc.mem_read(0x20021004, 12))
    return code, bytes(uc.mem_read(0x20021010, n1)), bytes(uc.mem_read(0x20022010, n2))


def words():
    """50 argument lists of echo."""
    rng = random.Random('board:echo'); word = lambda: bytes(rng.randrange(1, 256) for _ in range(rng.randrange(17)))
    fixed = [[], [b'-n'], [b''], [b'', b''], [b'-n', b''], [b'-n', b'-n'], [b'a', b'-n'], [b'-nn'], [b'-'], [b'-n', b'x', b'y'], [b'0123456789abcdef'] * 3]
    return fixed + [([b'-n'] if rng.random() < .3 else []) + [word() for _ in range(rng.randrange(3))] for _ in range(39)]


def model(board, lines):
    with tempfile.NamedTemporaryFile('w', suffix='.txt') as f:
        f.write('\n'.join(lines) + '\n'); f.flush()
        out = sp.run([board, f.name], capture_output=True, text=True, check=True).stdout.splitlines()
    res = []
    for l in out:
        if l.startswith('stopped'): res.append((l, None, 0)); continue
        p = l.split('|'); x = list(map(int, p[0].split()))
        res.append(([tuple(x[i:i + 3]) for i in range(0, len(x), 3)], int(p[1]) if len(p) == 3 else None, int(p[-1])))
    return res


def inputs(name, folder):
    if folder:                                                  # the inputs and the seed of the frozen check
        pid = {'blinky': 'CD1', 'systick': 'CD2'}[name]
        spec = importlib.util.spec_from_file_location('s', pathlib.Path(folder) / f'programs/development/{pid}/samples.py')
        m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
        return list(m.samples(random.Random('cc2lean-cortex-v1:' + pid)))
    rng = random.Random('board:' + name); word = lambda: rng.getrandbits(32)
    if name == 'blinky': return [([word() for _ in range(3)], k) for k in range(12)]
    return [([word() for _ in range(4)], [rng.randrange(29, 90) for _ in range(n)], rng.randrange(29, 90))
            for n in (0, 1, 2, 499, 500, 501, 1000, 1001, 1500, 2000)]


def qemu(ticks=2000):
    """Peripheral writes and exception entries of the first `ticks` ticks, without the SysTick registers, which qemu does not log."""
    img = flash('systick'); img[0:4] = struct.pack('<I', 0x20020000); base = {'RCC': 0x40023800, 'GPIOB': 0x40020400}
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d); (d / 'i.bin').write_bytes(img); log = d / 'log'
        p = sp.Popen(['qemu-system-arm', '-M', 'netduinoplus2', '-icount', 'shift=3,sleep=off', '-display', 'none', '-monitor', 'none',
                      '-serial', 'none', '-kernel', str(d / 'i.bin'), '-d', 'unimp,int,guest_errors', '-D', str(log)])
        try:
            for _ in range(300):
                time.sleep(.1)
                if log.exists() and log.stat().st_size > 400 * (ticks + 50): break
        finally: p.kill(); p.wait()
        ev = []; n = 0
        for l in log.open(errors='replace'):
            if m := re.search(r'taking pending \w+ exception (\d+)', l):
                n += 1
                if n > ticks: break
                ev.append((0, int(m[1]), 0))
            elif m := re.search(r'(\S+): unimplemented device write \(size (\d), offset (0x[0-9a-f]+), value (0x[0-9a-f]+)\)', l):
                ev.append((int(m[2]), base[m[1]] + int(m[3], 16), int(m[4], 16)))
    return ev


if __name__ == '__main__':
    a = argparse.ArgumentParser(); a.add_argument('board'); a.add_argument('--samples'); a.add_argument('--full', action='store_true')
    a.add_argument('--qemu', action='store_true'); a.add_argument('--json'); a = a.parse_args(); rep, fail = {}, 0
    for name in ('blinky', 'systick'):
        S = inputs(name, a.samples); delay = 0 if a.full else 50; rng = random.Random(1)
        L = model(a.board, [' '.join(map(str, ['blinky', k, delay, *r])) for r, k in S] if name == 'blinky' else
                  [' '.join(map(str, ['systick', t, *r, *g])) for r, g, t in S])
        ok = events = steps = 0
        for s, (ev, n, st) in zip(S, L, strict=True):
            want = unicorn(name, s, delay, rng); good = (ev, n) == want; ok += good; events += len(want[0]); steps += st
            if not good: print(f'{name} differs: {str(s)[:200]}\n  model {str(ev)[:300]} {n}\n  unicorn {str(want)[:300]}')
        print(f'{name}: {ok} of {len(S)} runs equal, {events} events, {steps} instructions'); fail += len(S) - ok
        rep[name] = {'runs': len(S), 'equal': ok, 'events': events, 'model_instructions': steps, 'image_unchanged': a.full or name == 'systick'}
    W = words(); pack = lambda w: str(int.from_bytes(b'\1' + w, 'big'))
    for prof in ('v6m', 'v7m'):
        with tempfile.NamedTemporaryFile('w', suffix='.txt') as f:
            f.write(''.join(' '.join(['echo', prof, *map(pack, [b'echo', *w])]) + '\n' for w in W)); f.flush()
            L = sp.run([a.board, f.name], capture_output=True, text=True, check=True).stdout.splitlines()
        ok = 0
        for w, l in zip(W, L, strict=True):
            c, o, e = echo(prof, [b'echo', *w], rng); n = w[:1] == [b'-n']
            good = l.split() == [str(c), str(len(o)), str(len(e)), *map(str, o)] and (c, o, e) == (0, b' '.join(w[n:]) + b'\n' * (not n), b'')
            ok += good
            if not good: print('echo differs', prof, w, l[:200], c, o, e)
        print(f'echo {prof}: {ok} of {len(W)} runs equal'); fail += len(W) - ok; rep['echo_' + prof] = {'runs': len(W), 'equal': ok, 'image_unchanged': True}
    if a.qemu:
        (ev, n, _), got = model(a.board, ['systick 1000 0 0 0 0 ' + '1000 ' * 2000])[0], qemu()
        ok = [e for e in ev if e[1] < 0xE0000000] == got and n == 2000; fail += not ok
        print(f'systick in qemu: {"equal" if ok else "differs"}, {len(got)} events')
        rep['systick_qemu'] = {'machine': 'netduinoplus2 (STM32F405)', 'equal': ok, 'events': len(got), 'image_unchanged': False,
                               'change': 'initial SP 0x20020000, the end of the SRAM of this machine'}
    if a.json: pathlib.Path(a.json).write_text(json.dumps(rep, indent=1) + '\n')
    sys.exit(fail > 0)

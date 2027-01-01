#!/usr/bin/env python3
"""Find everything that a call of the ELF's entry point can reach, from the ELF alone.

Code is followed instruction by instruction from the entry: branches, calls, jump tables, literal pools and
address constants. Data objects named by reached code are followed through the pointers that they hold.
An indirect call may go to any function whose address is taken in reached code or data, so all of those are
included. If no address is taken, such a call has no possible target in the image: it is reported as dead, and
running it would be a fault at the first fetch. Anything that cannot be settled this way raises Refused with its cause."""
import bisect, collections, io, json, pathlib, struct, sys
import capstone
from capstone import arm
from elftools.common.exceptions import ELFError
from elftools.elf.elffile import ELFFile
from common import *


class Refused(Exception):
    def __init__(self, cause, detail):
        super().__init__(f'{cause}: {detail}')
        self.cause = cause


class Forms:
    """The frozen instruction list of a profile: which form owns an encoded instruction."""
    def __init__(self, profile):
        self.f = [(f['id'], f['width'], [(int(e['mask'], 16), int(e['match'], 16)) for e in f['encoding']],
                   [(int(e['mask'], 16), int(e['match'], 16)) for e in f.get('except', [])])
                  for f in json.loads((profiles_dir() / f'{profile}.json').read_text())['forms']]
        self.cache = {}

    def owner(self, word, width):
        if (word, width) not in self.cache:
            hits = [(bin(m).count('1'), i) for i, w, enc, exc in self.f if w == width
                    for m, v in enc if word & m == v and not any(word & a == b for a, b in exc)]
            self.cache[word, width] = max(hits)[1] if hits else None
        return self.cache[word, width]


class Image:
    def __init__(self, path, profile):
        self.path, self.profile, self.forms = pathlib.Path(path), profile, Forms(profile)
        self.raw = self.path.read_bytes()
        e = ELFFile(io.BytesIO(self.raw))
        if e['e_machine'] != 'EM_ARM' or e['e_type'] != 'ET_EXEC' or not e.little_endian:
            raise Refused('format', 'not a static little-endian ARM executable')
        if not e['e_entry'] & 1:
            raise Refused('format', 'the entry is not Thumb code')
        self.entry = e['e_entry'] & ~1
        self.segs = [(s['p_vaddr'], s['p_memsz'], s.data().ljust(s['p_memsz'], b'\0'), s['p_flags'], s['p_filesz'])
                     for s in e.iter_segments() if s['p_type'] == 'PT_LOAD' and s['p_memsz']]
        self.funcs, self.objs, self.maps, self.names, marks = {}, {}, [], {}, set()
        if e.get_section_by_name('.symtab') is None:
            raise Refused('format', 'no symbol table (stripped)')
        for s in e.get_section_by_name('.symtab').iter_symbols():
            v, t = s['st_value'], s['st_info']['type']
            if s['st_shndx'] == 'SHN_UNDEF' or v == ABSENT:
                if v == ABSENT:
                    self.names.setdefault(ABSENT, []).append(s.name)
                continue
            if s.name[:2] in ('$t', '$d', '$a'):
                self.maps.append((v, s.name[1])); continue
            if t == 'STT_FUNC':
                self.funcs[v & ~1] = max(self.funcs.get(v & ~1, 0), s['st_size']); marks.add(v & ~1)
                self.names.setdefault(v & ~1, []).append(s.name)
            elif t in ('STT_OBJECT', 'STT_NOTYPE') and s.name:
                self.objs[v] = max(self.objs.get(v, 0), s['st_size']); marks.add(v)
                self.names.setdefault(v, []).append(s.name)
        # a mapping symbol at the same address as a later one wins; '$t' sorts after '$d'
        self.maps.sort()
        self.mapk = [m[0] for m in self.maps]
        self.marks = sorted(marks | {b for a, n, *_ in self.segs for b in (a, a + n)})
        self.sections = [(s['sh_addr'], s['sh_addr'] + s['sh_size']) for s in e.iter_sections() if s['sh_flags'] & 2 and s['sh_size']]
        self.code = [(s['sh_addr'], s['sh_addr'] + s['sh_size']) for s in e.iter_sections() if s['sh_flags'] & 4 and s['sh_size']]
        # every allocated, writable section that is not empty: (address, size, thread-local)
        self.wsecs = sorted((s['sh_addr'], s['sh_size'], bool(s['sh_flags'] & 0x400)) for s in e.iter_sections()
                            if s['sh_flags'] & 3 == 3 and s['sh_size'])
        self.cs = capstone.Cs(capstone.CS_ARCH_ARM, capstone.CS_MODE_THUMB | capstone.CS_MODE_MCLASS)
        self.cs.detail = True

    def name(self, a):
        return self.names.get(a, [hex(a)])[0]

    def seg(self, a):
        return next((s for s in self.segs if s[0] <= a < s[0] + s[1]), None)

    def read(self, a, n):
        s = self.seg(a)
        if not s or a + n > s[0] + s[1]:
            raise Refused('address', f'{a:#x} is outside the image')
        return s[2][a - s[0]:a - s[0] + n]

    def w32(self, a):
        return struct.unpack('<I', self.read(a, 4))[0]

    def kind(self, a):
        if not any(s <= a < t for s, t in self.code):
            return 'd'
        i = bisect.bisect_right(self.mapk, a) - 1
        return self.maps[i][1] if i >= 0 else None

    def extent(self, a):
        """The object around `a`: its symbol's range, or the gap between symbols where no symbol names it."""
        i = bisect.bisect_right(self.marks, a) - 1
        lo, hi = self.marks[i], self.marks[i + 1]
        n = self.objs.get(lo, 0)
        if n and a < lo + n:
            return lo, lo + n
        lo += n
        for s, t in self.sections:
            if s <= a < t:
                lo, hi = max(lo, s), min(hi, t)
        return lo, hi

    def explore(self):
        self.insn, self.succ, self.calls = {}, collections.defaultdict(set), collections.defaultdict(set)
        self.data, self.tables, self.taken, self.indirect, self.reached = set(), {}, {}, {}, set()
        self.returns, missing, self.owner, self.noreturn = set(), {}, {}, {}
        todo = [(self.entry, self.entry)]
        refs = []

        def ref(v, why):
            if v == ABSENT:
                missing[why] = self.names[ABSENT]; return
            s = self.seg(v & ~1)
            if not s:
                return
            if s[3] & 1 and self.kind(v & ~1) == 't':
                if v & 1 and (v & ~1) in self.funcs:
                    self.taken.setdefault(v & ~1, why)
                return
            r = self.extent(v)
            if r not in self.data:
                self.data.add(r)
                for a in range((r[0] + 3) & ~3, r[1] - 3, 4):
                    ref(self.w32(a), f'data {self.name(r[0])}+{a - r[0]:#x}')

        while True:
            if not todo and self.indirect:
                todo = [(f, f) for f in sorted(set(self.taken) - self.reached)]
            if not todo:  # code after a call counts as reached once the callee can return
                for pc, (t, nxt, fn) in sorted(self.noreturn.items()):
                    if self.may_return(t, set()):
                        del self.noreturn[pc]; self.succ[pc].add(nxt); todo.append((nxt, fn))
            if not todo:
                break
            pc, fn = todo.pop()
            if pc == fn:
                self.reached.add(fn)
            if pc in self.insn:
                continue
            i = self.decode(pc)
            self.insn[pc], self.owner[pc] = i, fn
            nxt = pc + i.size
            ops, ids = i.operands, i.id
            cond = i.cc not in (arm.ARM_CC_AL, arm.ARM_CC_INVALID) or pc in self.it
            m = i.mnemonic.split('.')[0]
            go = lambda *t: [self.succ[pc].add(x) or todo.append((x, fn)) for x in t]
            if m.startswith('it') and ids == arm.ARM_INS_IT:
                a = nxt
                for _ in range(len(m) - 1):
                    self.it.add(a); a += 2 if self.halfword(a) < 0xe800 else 4
            # address constants
            for o in ops:
                if o.type == arm.ARM_OP_MEM and o.mem.base == arm.ARM_REG_PC and ids not in (arm.ARM_INS_TBB, arm.ARM_INS_TBH):
                    a = ((pc + 4) & ~3) + o.mem.disp
                    n = {'b': 1, 'h': 2, 'd': 8}.get(m[3:].replace('s', '')[:1], 4)
                    self.data.add((a, a + n))
                    if n >= 4:
                        for k in range(0, n, 4):
                            ref(self.w32(a + k), f'{self.name(fn)}+{pc - fn:#x}')
            if ids == arm.ARM_INS_ADR:
                a = ((pc + 4) & ~3) + ops[1].imm
                if not (self.kind(a) == 'd' and self.poolref(pc)):
                    ref(a, f'{self.name(fn)}+{pc - fn:#x}')
            if ids == arm.ARM_INS_MOVT:
                for v in self.pairs(pc, fn, ops[0].reg, ops[1].imm):
                    ref(v, f'{self.name(fn)}+{pc - fn:#x}')
            # control flow
            if ids == arm.ARM_INS_BL:
                t = ops[0].imm & ~1
                if t == ABSENT & ~1:
                    missing[f'{self.name(fn)}+{pc - fn:#x}'] = self.names[ABSENT]; continue
                self.calls[pc].add(t); todo.append((t, t))
                self.noreturn[pc] = (t, nxt, fn)  # until the callee is seen to return
            elif ids == arm.ARM_INS_B:
                if (ops[0].imm & ~1) == ABSENT & ~1:
                    missing[f'{self.name(fn)}+{pc - fn:#x}'] = self.names[ABSENT]
                else:
                    t = ops[0].imm
                    if t in self.funcs and t != fn:
                        self.calls[pc].add(t); todo.append((t, t))
                    else:
                        go(t)
                if cond:
                    go(nxt)
            elif ids in (arm.ARM_INS_CBZ, arm.ARM_INS_CBNZ):
                go(ops[1].imm, nxt)
            elif ids == arm.ARM_INS_BLX:
                self.indirect[pc] = i.reg_name(ops[0].reg); go(nxt)
            elif ids == arm.ARM_INS_BX:
                if ops[0].reg == arm.ARM_REG_LR or self.popped(pc, ops[0].reg):
                    self.returns.add(pc)
                else:
                    self.indirect[pc] = i.reg_name(ops[0].reg)
                if cond:
                    go(nxt)
            elif ids in (arm.ARM_INS_TBB, arm.ARM_INS_TBH):
                n = 1 if ids == arm.ARM_INS_TBB else 2
                go(*self.table(pc, nxt, n, lambda e: nxt + 2 * e))
            elif self.writes_pc(i):
                if ids in (arm.ARM_INS_POP, arm.ARM_INS_LDM) or (ids == arm.ARM_INS_LDR and ops[1].mem.base == arm.ARM_REG_SP):
                    self.returns.add(pc)
                    if cond:
                        go(nxt)
                else:
                    go(*self.computed(pc, i))
            elif ids in (arm.ARM_INS_UDF, arm.ARM_INS_TRAP):
                pass
            else:
                go(nxt)
        if missing:
            w = next(iter(missing))
            raise Refused('missing symbol', f'one of {", ".join(self.names[ABSENT])} is used at {w}')
        return self

    def may_return(self, f, seen):
        if f in seen:
            return False
        seen.add(f)
        mine = [p for p in self.insn if self.owner[p] == f]
        return any(p in self.returns or (p in self.indirect and self.insn[p].id == arm.ARM_INS_BX) or
                   (self.insn[p].id == arm.ARM_INS_B and any(self.may_return(t, seen) for t in self.calls.get(p, ()))) for p in mine)

    it = property(lambda s: s.__dict__.setdefault('_it', set()))

    def halfword(self, a):
        return struct.unpack('<H', self.read(a, 2))[0]

    def decode(self, pc):
        s = self.seg(pc)
        if not s or not s[3] & 1 or self.kind(pc) != 't':
            raise Refused('control flow', f'{pc:#x} is not code')
        h = self.halfword(pc)
        wide = h >= 0xe800
        word = h << 16 | self.halfword(pc + 2) if wide else h
        form = self.forms.owner(word, 32 if wide else 16)
        i = next(self.cs.disasm(self.read(pc, 4 if wide else 2), pc), None)
        if form is None or i is None:
            raise Refused('unsupported instruction', f'{word:#x} at {pc:#x}')
        i.form = form
        return i

    def writes_pc(self, i):
        return arm.ARM_REG_PC in i.regs_access()[1] or any(o.type == arm.ARM_OP_REG and o.reg == arm.ARM_REG_PC and o.access & 2 for o in i.operands)

    def before(self, pc, n):
        """Up to n reached instructions that run straight before pc."""
        out = []
        while len(out) < n:
            p = next((q for q in (pc - 2, pc - 4) if q in self.insn and self.insn[q].size == pc - q), None)
            if p is None:
                break
            out.append(self.insn[p]); pc = p
        return out

    def popped(self, pc, reg):
        for i in self.before(pc, 8):
            if reg in i.regs_access()[1]:
                return i.id == arm.ARM_INS_POP or (i.id == arm.ARM_INS_LDR and i.operands[1].mem.base == arm.ARM_REG_SP)
        return False

    def pairs(self, pc, fn, reg, hi):
        """Values that a MOVT can complete: the nearest MOVW of the register before it in the code."""
        for q in sorted((q for q in self.insn if q < pc and self.owner[q] == fn), reverse=True):
            i = self.insn[q]
            if i.id == arm.ARM_INS_MOVW and i.operands[0].reg == reg or (i.id == arm.ARM_INS_MOV and i.operands[0].reg == reg and i.operands[1].type == arm.ARM_OP_IMM):
                return [hi << 16 | i.operands[1].imm & 0xffff]
        return [hi << 16]

    def poolref(self, pc):
        """Is this ADR the base of a jump table (loaded from and moved to PC right after)?"""
        a = pc
        for _ in range(4):
            a += 2 if self.halfword(a) < 0xe800 else 4
            if self.halfword(a) & 0xff87 == 0x4687:
                return True
        return False

    def table(self, pc, base, n, target):
        """Read table entries until the first target or the end of the data that starts at `base`."""
        if self.kind(base) != 'd':
            raise Refused('jump table', f'no table after {pc:#x}')
        out, a, stop = [], base, base + 0x10000
        while a + n <= stop and self.kind(a) == 'd':
            t = target(int.from_bytes(self.read(a, n), 'little'))
            if t <= a or self.kind(t) != 't':
                if out and stop - a < 4:
                    break  # padding before the first target
                raise Refused('jump table', f'entry {len(out)} of the table at {base:#x} leads to {t:#x}')
            out.append(t); a += n; stop = min(stop, t)
        self.data.add((base, a)); self.tables[pc] = out
        return out

    def computed(self, pc, i):
        p = self.before(pc, 3)
        # adds rX, pc ; ldrb/ldrh rX, [rX, #4] ; lsls rX, rX, #1 ; add pc, rX
        if i.id == arm.ARM_INS_ADD and len(p) == 3 and p[1].id in (arm.ARM_INS_LDRB, arm.ARM_INS_LDRH) and p[2].id == arm.ARM_INS_ADD \
                and p[2].operands[-1].reg == arm.ARM_REG_PC:
            base = p[2].address + 4 + p[1].operands[1].mem.disp
            return self.table(pc, base, 1 if p[1].id == arm.ARM_INS_LDRB else 2, lambda e: pc + 4 + 2 * e)
        # adr rB, table ; ldr rX, [rB, rI] ; mov pc, rX
        if i.id == arm.ARM_INS_MOV:
            p = self.before(pc, 8)
            load = next((k for k, q in enumerate(p) if i.operands[1].reg in q.regs_access()[1]), len(p))
            for q in p[load + 1:] if load < len(p) and p[load].id == arm.ARM_INS_LDR else []:
                if q.id == arm.ARM_INS_ADR and q.operands[0].reg == p[load].operands[1].mem.base:
                    return self.table(pc, ((q.address + 4) & ~3) + q.operands[1].imm, 4, lambda e: e & ~1)
        raise Refused('unresolved indirect jump', f'{i.mnemonic} {i.op_str} at {pc:#x}')

    def ranges(self):
        """The bytes to import: whole reached functions, literals, tables and data objects, merged."""
        r = {(a, a + i.size) for a, i in self.insn.items()} | set(self.data)
        for f in self.reached:
            n = self.funcs.get(f, 0)
            if n:
                r.add((f, f + n))
        r = [(max(a, s[0]), min(b, s[0] + s[1])) for a, b in r for s in self.segs if a < s[0] + s[1] and b > s[0]]
        out = []
        for a, b in sorted(r):
            if out and a <= out[-1][1] + 3 and self.seg(a) is self.seg(out[-1][0]):
                out[-1][1] = max(out[-1][1], b)
            else:
                out.append([a, b])
        return out

    def start_data(self):
        """The image's start data: every writable section of the ELF, whole, as (address, size), whatever the entry reaches.
        Or a cause why this ELF has no such list. Then no theorem from start data is stated, and nothing else changes."""
        out = []
        for a, n, tls in self.wsecs:
            if tls:
                return 'a writable section is thread-local'
            home = [s for s in self.segs if s[0] <= a and a + n <= s[0] + s[1]]
            if len(home) != 1 or not home[0][3] & 2:
                return 'a writable section is not in one writable segment'
            if out and a < out[-1][0] + out[-1][1]:
                return 'writable sections overlap'
            out.append((a, n))
        return out

    def summary(self):
        rs = self.ranges()
        seg = lambda a: self.seg(a)
        return {'entry': self.entry, 'elf_sha256': sha(self.raw), 'instructions': len(self.insn),
                'functions': len(self.reached), 'indirect_calls': len(self.indirect),
                'indirect_targets': [self.name(f) for f in sorted(self.taken)] if self.indirect else [],
                'dead_indirect_calls': [] if self.taken else [f'{self.name(self.owner[p])}+{p - self.owner[p]:#x}' for p in sorted(self.indirect)],
                'noreturn_calls': len(self.noreturn), 'jump_tables': len(self.tables), 'forms': sorted({i.form for i in self.insn.values()}),
                'ranges': [{'addr': a, 'size': b - a, 'writable': bool(seg(a)[3] & 2), 'code': any(a <= p < b for p in self.reached)} for a, b in rs]}


BLOCK = 1024


def lean_chunk(im, r):
    data = im.read(r['addr'], r['size'])
    blocks = [int.from_bytes(data[i:i + BLOCK], 'little') for i in range(0, len(data), BLOCK)]
    while blocks and not blocks[-1]:
        blocks.pop()
    return f"  ⟨{r['addr']:#010x}#32, {r['size']}, [{', '.join(hex(b) for b in blocks)}]⟩"


def lean_start(im):
    """The constant `startData` of CortexM/Machine/StartData.lean, or a comment that says why there is none.
    The bytes come from the load segment, like those of the image."""
    st = im.start_data()
    if isinstance(st, str):
        return f'\n-- No startData: {st}.\n'
    body = '[' + ',\n'.join(lean_chunk(im, {'addr': a, 'size': n}) for a, n in st).strip() + ']'
    return f'''
/-- Every writable section of the ELF with its initial contents, whole. Generated from the ELF alone. -/
def startData : List Chunk := {body}
'''


def lean_module(im, s, ns, extra=''):
    """The Lean value for this image, in the form of CortexM/Machine/Image.lean."""
    part = lambda w: '[' + ',\n'.join(lean_chunk(im, r) for r in s['ranges'] if r['writable'] == w).strip() + ']'
    return f"""import CortexM.Machine.Aapcs
/-! Generated by tools/cohort/importer.py. Do not edit. -/
namespace {ns}
open CortexM.Machine

def image : Image where
  profile := .{'v6m' if im.profile == 'armv6m' else 'v7m'}
  sha256 := "{s['elf_sha256']}"
  entry := {s['entry']:#010x}#32
  code := {part(False)}
  data := {part(True)}
{lean_start(im)}{extra}
end {ns}
"""


def main():
    """importer.py PROFILE ELF NAMESPACE LEAN_FILE JSON_FILE"""
    p, elf, ns, lean, js = sys.argv[1:]
    im = Image(elf, p).explore()
    s = im.summary()
    pathlib.Path(lean).write_text(lean_module(im, s, ns))
    pathlib.Path(js).write_text(json.dumps({**s, 'insns': sorted(im.insn), 'succ': {str(k): sorted(v) for k, v in sorted(im.succ.items())},
                                            'names': {str(f): im.name(f) for f in sorted(im.reached)}}) + '\n')


if __name__ == '__main__':
    main()

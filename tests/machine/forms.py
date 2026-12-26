"""Instruction forms of the two profiles and the rule which of their words have a defined meaning.

Written from the ARMv6-M and ARMv7-M manuals' UNPREDICTABLE and UNDEFINED conditions, separately from
the Lean decoder. `owner` gives the form of a word, `legal` says whether the model must accept it."""
import json, pathlib

HERE = pathlib.Path(__file__).resolve().parent

class Profile:
    def __init__(self, name):
        self.name = name
        self.forms = json.loads((HERE / 'profiles' / f'arm{name}.json').read_text())['forms']
        self.by_id = {f['id']: f for f in self.forms}
        self.pat = {16: [], 32: []}
        for f in self.forms:
            f['pairs'] = [(int(e['mask'], 16), int(e['match'], 16)) for e in f['encoding']]
            f['exc'] = [(int(e['mask'], 16), int(e['match'], 16)) for e in f.get('except', [])]
            for m, v in f['pairs']:
                self.pat[f['width']].append((bin(m).count('1'), m, v, f))
        for w in self.pat: self.pat[w].sort(key=lambda t: -t[0])
        # candidates by the top five bits of a 32-bit word's first halfword and the four below
        self.idx = {}

    def owner(self, w, width):
        if width == 32:
            k = w >> 23
            c = self.idx.get(k)
            if c is None:
                c = self.idx[k] = [t for t in self.pat[32] if (t[2] ^ w) & t[1] & 0xFF800000 == 0]
        else: c = self.pat[16]
        for _, m, v, f in c:
            if w & m == v and not any(w & a == b for a, b in f['exc']): return f
        return None

    def legal(self, w, width):
        f = self.owner(w, width)
        return bool(f) and ok(f['id'], w, width, self.name)

def bits(w, hi, lo): return w >> lo & (1 << hi - lo + 1) - 1
def ones(x): return bin(x).count('1')
def bad(*rs): return any(r in (13, 15) for r in rs)

def ok16(i, w, v6):
    if i in ('ADD_reg_high', 'CMP_reg_high'):
        d, m = w >> 4 & 8 | w & 7, bits(w, 6, 3)
        if i[0] == 'A': return not (d == 15 and m == 15)
        return not (d < 8 and m < 8) and d != 15 and m != 15
    if i == 'BLX': return bits(w, 6, 3) != 15
    if i == 'BX': return not (v6 and bits(w, 6, 3) == 15)
    if i in ('PUSH', 'POP'): return w & 0x1FF != 0
    if i == 'LDM': return w & 0xFF != 0
    if i == 'STM':                                   # base in the list, not lowest: UNKNOWN value stored
        l, n = w & 0xFF, bits(w, 10, 8)
        return l != 0 and (not l >> n & 1 or l & (1 << n) - 1 == 0)
    if i in ('CPSIE', 'CPSID'): return w & 3 != 0 and not (v6 and w & 1)
    if i == 'IT':
        c, m = bits(w, 7, 4), w & 15
        return m != 0 and c != 15 and not (c == 14 and ones(m) != 1)
    if i == 'B_cond': return bits(w, 11, 8) < 14
    return True

def imm_ok(w):
    """ThumbExpandImm: a repeated zero byte is UNPREDICTABLE."""
    return not (bits(w, 26, 26) == 0 and bits(w, 14, 14) == 0 and bits(w, 13, 12) != 0 and w & 0xFF == 0)

def ok32(i, w, v6):
    n, t, d, m, s = bits(w, 19, 16), bits(w, 15, 12), bits(w, 11, 8), w & 15, w >> 20 & 1
    base, _, kind = i.rpartition('_')
    sh, imm = kind == 'shift', kind.startswith('imm')
    amount, typ = bits(w, 14, 12) << 2 | bits(w, 7, 6), bits(w, 5, 4)
    P, U, W, L = w >> 24 & 1, w >> 23 & 1, w >> 21 & 1, w >> 20 & 1
    if sh or i in ('AND_imm','BIC_imm','ORR_imm','ORN_imm','EOR_imm','ADD_imm','ADC_imm','SBC_imm','SUB_imm','RSB_imm.W',
                   'TST_imm','TEQ_imm','CMN_imm','CMP_imm','MVN_imm','MOV_imm'):
        if sh and bad(m) or not sh and not imm_ok(w): return False
        if base in ('AND', 'EOR', 'BIC', 'ORR', 'ORN', 'ADC', 'SBC', 'RSB'): return not bad(d, n)
        if base in ('TST', 'TEQ'): return not bad(n)
        if base in ('CMN', 'CMP'): return n != 15
        if base in ('MVN', 'MOV'): return not bad(d)
        if d == 15 or n == 15: return False          # ADD, SUB
        return d != 13 or n == 13 and (imm or typ == 0 and amount <= 3)
    if i in ('ADDW_imm12', 'SUBW_imm12'): return d != 15 and (d != 13 or n == 13)
    if i in ('ADR_add', 'ADR_sub', 'MOVW', 'MOVT'): return not bad(d)
    if i == 'LSL_imm.W' and amount == 0 and not s:   # MOV.W register
        return d != 15 and m != 15 and not (d == 13 and m == 13)
    if i in ('LSL_imm.W', 'LSR_imm.W', 'ASR_imm.W', 'ROR_imm', 'RRX'): return not bad(d, m)
    if i in ('LSL_reg.W', 'LSR_reg.W', 'ASR_reg.W', 'ROR_reg.W', 'MUL.W', 'SDIV', 'UDIV'): return not bad(d, n, m)
    if i in ('SSAT', 'USAT'): return not bad(d, n)
    if i in ('SBFX', 'UBFX'): return not bad(d, n) and amount + (w & 31) <= 31
    if i == 'BFI': return not bad(d) and n != 13 and w & 31 >= amount
    if i == 'BFC': return not bad(d) and w & 31 >= amount
    if i in ('RBIT', 'CLZ', 'REV.W', 'REV16.W', 'REVSH.W'): return n == m and not bad(d, m)
    if i in ('SXTH.W', 'SXTB.W', 'UXTH.W', 'UXTB.W'): return not bad(d, m)
    if i == 'MLA': return not bad(d, n, m) and t != 13
    if i == 'MLS': return not bad(d, n, m, t)
    if i in ('SMULL', 'UMULL', 'SMLAL', 'UMLAL'): return not bad(d, t, n, m) and d != t
    if i.startswith('PLD') or i.startswith('PLI'): return not (i.endswith('reg') and bad(m))
    if i in ('LDRD_imm', 'STRD_imm', 'LDRD_lit'):
        if bad(t, d): return False
        if i == 'LDRD_lit': return t != d
        return n != 15 and not (W and n in (t, d)) and not (i == 'LDRD_imm' and t == d)
    if i in ('STM.W', 'STMDB', 'LDM.W', 'LDMDB'):
        l = w & 0xFFFF
        if n == 15 or ones(l) < 2 or l >> 13 & 1 or W and l >> n & 1: return False
        return l >> 14 != 3 if i[0] == 'L' else not l >> 15
    if i == 'STREX': return not bad(d, t) and n != 15 and d not in (n, t)
    if i in ('STREXB', 'STREXH'): return not bad(m, t) and n != 15 and m not in (n, t)
    if i in ('LDREX', 'LDREXB', 'LDREXH'): return not bad(t) and n != 15
    if i in ('TBB', 'TBH'): return n != 13 and not bad(m)
    if i[:3] in ('LDR', 'STR'):
        store, word = i[0] == 'S', i.split('_')[0] in ('LDR', 'STR', 'LDRT', 'STRT')
        if i[-1] == 'T': return n != 15 and not bad(t)
        if n == 15 and kind != 'lit' and kind != 'lit.W': return False
        if kind == 'reg.W' and bad(m): return False
        if kind == 'imm8' and w >> 8 & 1 and n == t: return False
        if word: return not (store and t == 15)
        return not bad(t)
    if i in ('MRS', 'MSR'):
        k = w & 0xFF
        sysm = {0, 1, 2, 3, 5, 6, 7, 8, 9, 16, 20} | (set() if v6 else {17, 18, 19})
        return k in sysm and (not bad(d) if i == 'MRS' else not bad(n) and bits(w, 11, 8) == 8)
    return True

def ok(i, w, width, prof):
    return (ok16 if width == 16 else ok32)(i, w, prof == 'v6m')

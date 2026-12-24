#!/usr/bin/env python3
"""Generate deterministic, independent concrete integer/condition-code vectors.

An intentionally small arithmetic oracle (no imports from the Lean model).
The operand/form tables use the ARMv6-M 16-bit Thumb encodings. Only the
low-register integer subset and NOP are covered; this is not an ISA emulator.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import random

MASK = (1 << 32) - 1
SIGN = 1 << 31
SEED = 0xC047E
OUT = Path(__file__).resolve().parents[2] / "CortexM" / "Tests.lean"


def signed(x: int) -> int:
    return x if x < SIGN else x - (1 << 32)


def nz(x: int, c: int, v: int) -> int:
    # n:z:c:v, most to least significant.
    return (int(bool(x & SIGN)) << 3) | (int(x == 0) << 2) | (c << 1) | v


def add(x: int, y: int, carry: int) -> tuple[int, int]:
    result = x + y + carry
    signed_result = signed(x) + signed(y) + carry
    return result & MASK, nz(
        result & MASK,
        int(result > MASK),
        int(not -SIGN <= signed_result < SIGN),
    )


def sub(x: int, y: int, borrow: int) -> tuple[int, int]:
    result = x - y - borrow
    signed_result = signed(x) - signed(y) - borrow
    return result & MASK, nz(
        result & MASK,
        int(result >= 0),
        int(not -SIGN <= signed_result < SIGN),
    )


def shift(op: str, value: int, amount: int, c: int, v: int) -> tuple[int, int]:
    if amount == 0:
        result = value
    elif op == "lsl":
        c = (value >> (32 - amount)) & 1 if amount <= 32 else 0
        result = (value << amount) & MASK
    elif op == "lsr":
        c = (value >> (amount - 1)) & 1 if amount <= 32 else 0
        result = value >> amount
    elif op == "asr":
        c = (value >> min(amount - 1, 31)) & 1
        result = (signed(value) >> amount) & MASK
    elif op == "ror":
        amount %= 32
        result = ((value >> amount) | (value << (32 - amount))) & MASK
        c = result >> 31
    else:
        raise AssertionError(op)
    return result, nz(result, c, v)


# Tables use mnemonic form, encoding family, opcode index. Shifts with a
# register source use bits 7:0 of the source, and immediate LSR/ASR use 32
# for an encoded immediate of zero.
FORMS = [
    ("nop", "fixed", 0),
    ("movReg", "movReg", 0),
    ("lslImm", "shiftImm", 0),
    ("lsrImm", "shiftImm", 1),
    ("asrImm", "shiftImm", 2),
    ("addReg", "threeReg", 0),
    ("subReg", "threeReg", 1),
    ("addImm3", "threeImm", 0),
    ("subImm3", "threeImm", 1),
    ("movImm", "imm8", 0),
    ("cmpImm", "imm8", 1),
    ("addImm", "imm8", 2),
    ("subImm", "imm8", 3),
] + [
    (name, "data", opcode)
    for opcode, name in enumerate(
        [
            "andReg", "eorReg", "lslReg", "lsrReg", "asrReg", "adcReg",
            "sbcReg", "rorReg", "tstReg", "negReg", "cmpReg", "cmnReg",
            "orrReg", "mulReg", "bicReg", "mvnReg",
        ]
    )
]

EDGE = [
    0, 1, 2, 7, 15, 31, 32, 33, 63, 64, 127, 128, 255, 256, 257,
    0x80000000, 0x80000001, 0x7FFFFFFE, 0x7FFFFFFF, 0xFFFFFFFE,
    0xFFFFFFFF, 0x55555555, 0xAAAAAAAA,
]


def encode(family: str, opcode: int, rd: int, rn: int, rm: int, imm: int) -> int:
    if family == "fixed":
        return 0xBF00
    if family == "movReg":
        return (rm << 3) | rd  # LSLS #0 alias
    if family == "shiftImm":
        return (opcode << 11) | (imm << 6) | (rm << 3) | rd
    if family == "threeReg":
        return 0x1800 | (opcode << 9) | (rm << 6) | (rn << 3) | rd
    if family == "threeImm":
        return 0x1C00 | (opcode << 9) | (imm << 6) | (rn << 3) | rd
    if family == "imm8":
        return 0x2000 | (opcode << 11) | (rd << 8) | imm
    if family == "data":
        return 0x4000 | (opcode << 6) | (rm << 3) | rd
    raise AssertionError(family)


def reference(
    name: str, family: str, rd: int, rn: int, rm: int, imm: int,
    regs: list[int], flags: int,
) -> tuple[list[int], int]:
    out = regs.copy()
    c, v = (flags >> 1) & 1, flags & 1
    first, second, third = regs[rd], regs[rn], regs[rm]
    if name == "nop":
        return out, flags
    write = True
    if name == "movImm":
        result, flags = imm, nz(imm, c, v)
    elif name == "movReg":
        result, flags = third, nz(third, c, v)
    elif name in {"lslImm", "lsrImm", "asrImm"}:
        amount = imm if name == "lslImm" or imm else 32
        result, flags = shift(name[:3], third, amount, c, v)
    elif name in {"lslReg", "lsrReg", "asrReg", "rorReg"}:
        result, flags = shift(name[:3], first, third & 0xFF, c, v)
    elif name in {"addReg", "subReg", "addImm3", "subImm3"}:
        rhs = third if family == "threeReg" else imm
        result, flags = (add if name.startswith("add") else sub)(second, rhs, 0)
    elif name in {"addImm", "subImm", "cmpImm"}:
        result, flags = (add if name == "addImm" else sub)(first, imm, 0)
        write = name != "cmpImm"
    elif name == "adcReg":
        result, flags = add(first, third, c)
    elif name == "sbcReg":
        result, flags = sub(first, third, 1 - c)
    elif name == "negReg":
        result, flags = sub(0, third, 0)
    elif name == "cmpReg":
        result, flags = sub(first, third, 0)
        write = False
    elif name == "cmnReg":
        result, flags = add(first, third, 0)
        write = False
    else:
        logical = {
            "andReg": first & third,
            "eorReg": first ^ third,
            "orrReg": first | third,
            "bicReg": first & (~third & MASK),
            "mvnReg": ~third & MASK,
            "mulReg": (first * third) & MASK,
            "tstReg": first & third,
        }
        result = logical[name]
        flags = nz(result, c, v)
        write = name != "tstReg"
    if write:
        out[rd] = result
    return out, flags


def vectors():
    rng = random.Random(SEED)
    for name, family, op in FORMS:
        cases = []
        for i in range(64):
            rd, rn, rm = rng.randrange(8), rng.randrange(8), rng.randrange(8)
            # First 32 cases include deliberately distinct operands; later
            # cases allow source/destination aliasing.
            if i < 32:
                rd, rn, rm = rng.sample(range(8), 3)
            vals = [rng.getrandbits(32) for _ in range(8)]
            if i < len(EDGE):
                vals[rd] = vals[rn] = EDGE[i]
                vals[rm] = EDGE[(i + 9) % len(EDGE)]
            elif i < 32:
                pair = [(0xFFFFFFFF, 1), (0x7FFFFFFF, 1),
                        (0x80000000, 1), (0, 1), (0, 0),
                        (1, 0xFFFFFFFF), (0x80000000, 0x80000000),
                        (0x7FFFFFFF, 0x7FFFFFFF), (0xFFFFFFFF, 0xFFFFFFFF)][i - len(EDGE)]
                vals[rd] = vals[rn] = pair[0]
                vals[rm] = pair[1]
            flags = i % 16
            pc = 0xFFFFFFFE if i == 0 else (rng.getrandbits(31) << 1)
            imm = 0
            if family == "shiftImm":
                imm = (i % 31) + 1 if name == "lslImm" else i % 32
            elif family == "threeImm":
                imm = i % 8
            elif family == "imm8":
                imm = [0, 1, 2, 7, 127, 128, 254, 255][i % 8] if i < 32 else rng.randrange(256)
            code = encode(family, op, rd, rn, rm, imm)
            expected, final_flags = reference(name, family, rd, rn, rm, imm, vals, flags)
            cases.append((code, vals, flags, pc, expected, final_flags))
        yield name, cases


def programs():
    """Sequences for composition and flag-dependence regression."""
    rng = random.Random(SEED ^ 0xABCD)
    for i in range(64):
        initial = [rng.getrandbits(32) for _ in range(8)]
        start_flags = i % 16
        pc = rng.getrandbits(31) << 1
        words = []
        regs, flags = initial.copy(), start_flags
        for j in range([1, 3, 7, 16, 64][i % 5]):
            name, family, op = FORMS[(i + j * 7) % len(FORMS)]
            rd, rn, rm = rng.randrange(8), rng.randrange(8), rng.randrange(8)
            imm = 0
            if family == "shiftImm":
                imm = rng.randrange(1 if name == "lslImm" else 0, 32)
            elif family == "threeImm":
                imm = rng.randrange(8)
            elif family == "imm8":
                imm = rng.randrange(256)
            words.append(encode(family, op, rd, rn, rm, imm))
            regs, flags = reference(name, family, rd, rn, rm, imm, regs, flags)
        yield words, initial, start_flags, pc, regs, flags


HEADER = """-- GENERATED by tests/fixtures/generate_vectors.py; do not edit manually.
-- Deterministic concrete tests. They are not universal ISA theorems.
import CortexM.Core

namespace CortexM.Validation

private structure Vector where
  code : Nat
  before : List Nat
  beforeFlags : Nat
  pc : Nat
  after : List Nat
  afterFlags : Nat

private def mkFlags (bits : Nat) : Flags :=
  { n := bits.testBit 3, z := bits.testBit 2,
    c := bits.testBit 1, v := bits.testBit 0 }

private def stateFrom (before : List Nat) (flags pc : Nat) : State :=
  { regs := fun r => BitVec.ofNat 32 (before[r.val]?.getD 0),
    flags := mkFlags flags, pc := BitVec.ofNat 32 pc }

private def stateMatches (result : State) (after : List Nat)
    (afterFlags pc : Nat) : Bool :=
  let actual := List.ofFn (fun (r : Reg) => (result.regs r).toNat)
  decide (actual = after) &&
    decide (result.flags = mkFlags afterFlags) &&
    decide (result.pc = BitVec.ofNat 32 pc)

private def check (t : Vector) : Bool :=
  let s := stateFrom t.before t.beforeFlags t.pc
  match stepWord (BitVec.ofNat 16 t.code) s with
  | none => false
  | some result => stateMatches result t.after t.afterFlags (t.pc + 2)

private structure Program where
  code : List Nat
  before : List Nat
  beforeFlags : Nat
  pc : Nat
  after : List Nat
  afterFlags : Nat

private def checkProgram (t : Program) : Bool :=
  match runWords (t.code.map (BitVec.ofNat 16)) (stateFrom t.before t.beforeFlags t.pc) with
  | none => false
  | some s => stateMatches s t.after t.afterFlags (t.pc + 2 * t.code.length)

"""

FOOTER = """-- The claimed subset of 16-bit encodings is precisely 0x0000..0x43ff
-- plus 0xbf00. Unsupported halfwords must never be treated as NOP.
private def accepted (h : Nat) : Bool :=
  (decode (BitVec.ofNat 16 h)).isSome

#guard (List.range 65536).all
  (fun h => accepted h == decide (h < 0x4400 ∨ h = 0xbf00))

-- Independently construct every accepted bit pattern from operand fields,
-- and check the full decoded constructor/operands, not merely acceptance.
private def decodesTo (h : Nat) (i : Instr) : Bool :=
  decide (decode (BitVec.ofNat 16 h) = some i)

private def regs : List Reg := List.ofFn id
private def allRegs (f : Reg → Bool) : Bool := regs.all f
private def allRegs2 (f : Reg → Reg → Bool) : Bool :=
  allRegs fun a => allRegs fun b => f a b
private def allRegs3 (f : Reg → Reg → Reg → Bool) : Bool :=
  allRegs fun a => allRegs2 fun b c => f a b c

#guard decodesTo 0xbf00 .nop
#guard allRegs2 (fun rd rm => (List.range 32).all (fun k =>
  let fields := 64*k + 8*rm.val + rd.val
  let amount := BitVec.ofNat 5 k
  decodesTo fields (if k = 0 then .movReg rd rm else .lslImm rd rm amount) &&
    decodesTo (0x800 + fields) (.lsrImm rd rm amount) &&
    decodesTo (0x1000 + fields) (.asrImm rd rm amount)))
#guard allRegs3 (fun rd rn rm =>
  let fields := 64*rm.val + 8*rn.val + rd.val
  decodesTo (0x1800 + fields) (.addReg rd rn rm) &&
    decodesTo (0x1a00 + fields) (.subReg rd rn rm))
#guard allRegs2 (fun rd rn => (List.range 8).all (fun k =>
  let fields := 64*k + 8*rn.val + rd.val
  decodesTo (0x1c00 + fields) (.addImm3 rd rn (BitVec.ofNat 3 k)) &&
    decodesTo (0x1e00 + fields) (.subImm3 rd rn (BitVec.ofNat 3 k))))
#guard allRegs (fun rd => (List.range 256).all (fun k =>
  let fields := 256*rd.val + k
  let imm := BitVec.ofNat 8 k
  decodesTo (0x2000 + fields) (.movImm rd imm) &&
    decodesTo (0x2800 + fields) (.cmpImm rd imm) &&
    decodesTo (0x3000 + fields) (.addImm rd imm) &&
    decodesTo (0x3800 + fields) (.subImm rd imm)))
private def dataForms : List (Reg → Reg → Instr) :=
  [.andReg, .eorReg, .lslReg, .lsrReg, .asrReg, .adcReg, .sbcReg,
   .rorReg, .tstReg, .negReg, .cmpReg, .cmnReg, .orrReg, .mulReg,
   .bicReg, .mvnReg]
#guard dataForms.length == 16
#guard (dataForms.zipIdx).all (fun (ctor, idx) =>
  allRegs2 fun rd rm =>
    decodesTo (0x4000 + 64*idx + 8*rm.val + rd.val) (ctor rd rm))

-- Representative unsupported and malformed execution requests.
#guard ([0x4400, 0x4800, 0x6000, 0xb500, 0xbd00, 0xbf10, 0xe000, 0xf000] : List Nat).all
  (fun h => (stepWord (BitVec.ofNat 16 h) State.zero).isNone)
#guard (stepWord 0xbf00 { State.zero with pc := 1 }).isNone
#guard (stepWord 0x2001 { State.zero with pc := 3 }).isNone
#guard (runWords [0xbf00, 0xe000, 0x2001] State.zero).isNone

end CortexM.Validation
"""


def hx(x: int) -> str:
    return hex(x)


def lean_list(xs: list[int]) -> str:
    return "[" + ", ".join(map(hx, xs)) + "]"


def generate() -> str:
    chunks = [HEADER]
    for mnemonic, cases in vectors():
        rows = [
            "  ⟨" + ", ".join((hx(code), lean_list(before), str(before_flags),
                             hx(pc), lean_list(after), str(after_flags))) + "⟩"
            for code, before, before_flags, pc, after, after_flags in cases
        ]
        chunks.append(f"private def {mnemonic}Cases : List Vector := [\n")
        chunks.append(",\n".join(rows) + "\n]\n")
        chunks.append(f"#guard {mnemonic}Cases.all check\n\n")
    chunks.append("private def programCases : List Program := [\n")
    chunks.append(",\n".join(
        "  ⟨" + ", ".join((lean_list(code), lean_list(before), str(before_flags),
                             hx(pc), lean_list(after), str(after_flags))) + "⟩"
        for code, before, before_flags, pc, after, after_flags in programs()
    ) + "\n]\n")
    chunks.append("#guard programCases.all checkProgram\n\n")
    chunks.append(FOOTER)
    return "".join(chunks)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    want = generate()
    if args.check:
        if not OUT.is_file() or OUT.read_text(encoding="utf8") != want:
            raise SystemExit("Generated Lean validation vectors are stale; rerun generator")
    else:
        OUT.write_text(want, encoding="utf8")
    program_count = sum(1 for _ in programs())
    print(f"{len(FORMS)} instruction forms × 64 concrete vectors = {len(FORMS)*64} cases; "
          f"{program_count} finite instruction sequences")


if __name__ == "__main__":
    main()

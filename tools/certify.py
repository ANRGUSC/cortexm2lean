"""Generate Lean proof candidates for a narrowly scoped Thumb register-body contract.

This does not certify an ELF loader, branch, BX LR, ABI, timing, interrupts, or
peripherals. Only Lean's successful checking of the generated theorem establishes
the stated model-level contract. Extraction and model correspondence are trusted.
"""
import argparse
import json
from pathlib import Path

from tools.ingest import Image, Function

SPECS = {
    "add": "s.regs 0 + s.regs 1",
    "sub": "s.regs 0 - s.regs 1",
    "xor": "s.regs 0 ^^^ s.regs 1",
    "and": "s.regs 0 &&& s.regs 1",
    "or": "s.regs 0 ||| s.regs 1",
    "mul": "s.regs 0 * s.regs 1",
    "identity": "s.regs 0",
}


def generate(fn: Function, digest: str, spec: str) -> str:
    """Return a candidate, never a proof verdict.

    User inputs are encoded as numbers and a fixed expression selected from
    SPECS, not interpolated as Lean source.
    """
    if spec not in SPECS:
        raise ValueError("unknown register-body specification")
    words = fn.halfwords()
    if len(words) < 2 or words[-1] != 0x4770:
        raise ValueError("expected a nonempty body followed by BX LR")
    body = words[:-1]
    # A Thumb-2 prefix is one 32-bit instruction, not two Thumb16 words.
    if any(w >> 11 in (0b11101, 0b11110, 0b11111) for w in body):
        raise ValueError("Thumb-2 instruction outside this model")
    if len(body) > 32:
        raise ValueError("body exceeds the initial certificate-generation budget")
    if len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
        raise ValueError("expected an ELF SHA-256 digest")
    vals = ", ".join(f"0x{w:04x}" for w in body)
    return f"""import CortexM.Core
import Std.Tactic.BVDecide

namespace Generated
set_option linter.unusedSimpArgs false
open CortexM
-- ELF SHA-256: {digest}
-- Entry VA: 0x{fn.address:08x}; terminal BX LR excluded from model.
-- Hypotheses: straight-line Thumb state, no IT block, faults, or interrupts.
def body : List Halfword := [{vals}]

-- Universally quantified over the modeled initial state, PC set to entry VA.
theorem body_correct (s : State) :
    (runWords body {{ s with pc := 0x{fn.address:08x} }}).map
      (fun t => t.regs 0) = some ({SPECS[spec]}) := by
  simp [body, runWords, stepWord, decode, step, exec, regAt, arith, setNZ, State.write] <;> bv_decide

end Generated
"""


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("symbol")
    p.add_argument("spec", choices=sorted(SPECS))
    p.add_argument("output", type=Path)
    a = p.parse_args(argv)
    try:
        img = Image(a.elf.read_bytes())
        fn = img.extract(a.symbol)
        source = generate(fn, img.digest, a.spec)
        a.output.write_text(source, encoding="utf-8")
    except (OSError, ValueError) as error:
        print(json.dumps({"status": "unsupported", "reason": str(error)}))
        return 2
    print(json.dumps({"status": "candidate", "output": str(a.output),
                      "elf_sha256": img.digest, **fn.metadata()}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

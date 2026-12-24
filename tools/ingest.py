# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Bhaskar Krishnamachari
# Adapted from ANRGUSC/arm2lean, arm2lean/elf.py (see docs/ingestion.md).
"""Extract exact Thumb STT_FUNC bytes from static ARM ELF32 executables.

Extraction is not decoding or a correctness certificate. In particular, the
Thumb symbol bit does not establish Cortex-M profile compatibility.
"""

import argparse
import json
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from struct import Struct, iter_unpack

HEADER = Struct("<16sHHIIIIIHHHHHH")
PROGRAM = Struct("<IIIIIIII")
SECTION = Struct("<IIIIIIIIII")
SYMBOL = Struct("<IIIBBH")

ADDRESS_LIMIT = 2**32


def region(data: bytes, offset: int, size: int) -> bytes:
    if offset < 0 or size < 0 or offset > len(data) or size > len(data) - offset:
        raise ValueError("truncated ELF region")
    return data[offset:offset + size]


@dataclass(frozen=True)
class Function:
    name: str
    address: int
    offset: int
    code: bytes

    def metadata(self) -> dict:
        return dict(symbol=self.name, address=hex(self.address), offset=self.offset,
                    size=len(self.code), code_sha256=sha256(self.code).hexdigest(),
                    mode="thumb")

    def halfwords(self) -> list[int]:
        """Architectural code units, not necessarily complete instructions."""
        return [word for word, in iter_unpack("<H", self.code)]


class Image:
    def __init__(self, data: bytes):
        # Snapshot mutable callers' buffers before hashing and parsing.
        data = bytes(data)
        self.data = data
        self.digest = sha256(data).hexdigest()
        ident, kind, arch, version, _, ph, sh, flags, ehsize, pe, pn, se, sn, ss = (
            HEADER.unpack(region(data, 0, HEADER.size))
        )
        if ident[:7] != b"\x7fELF\x01\x01\x01" or arch != 40 or version != 1:
            raise ValueError("expected little-endian ARM ELF32")
        if kind != 2:
            raise ValueError("expected linked ET_EXEC, not a relocatable object or PIE")
        if flags >> 24 != 5 or flags & 0x00800000:
            raise ValueError("expected ARM EABI5 without BE8 code")
        if ((ehsize, pe, se) != (HEADER.size, PROGRAM.size, SECTION.size)
                or not sn or sn >= 0xff00 or not pn or pn == 0xffff
                or ph < ehsize or sh < ehsize):
            raise ValueError("missing or unsupported ELF tables")

        self.loads = []
        for entry in PROGRAM.iter_unpack(region(data, ph, pe * pn)):
            tag, offset, addr, _, size, span, perms, align = entry
            if tag in (2, 3):
                raise ValueError("dynamic executables are unsupported")
            if tag == 1:
                if size > span or addr + span > ADDRESS_LIMIT:
                    raise ValueError("invalid load segment")
                region(data, offset, size)
                if align and (align & (align - 1) or (addr - offset) % align):
                    raise ValueError("invalid segment alignment")
                self.loads.append((addr, addr + span, offset, size, perms))

        self.sections = list(SECTION.iter_unpack(region(data, sh, se * sn)))
        if self.sections[0] != (0,) * 10:
            raise ValueError("invalid or extended section table")
        if ss and (ss >= sn or self.sections[ss][1] != 3):
            raise ValueError("invalid section name table")
        for section in self.sections[1:]:
            _, section_kind, _, _, offset, size, _, _, _, _ = section
            if section_kind in (6, 11):
                raise ValueError("dynamic executables are unsupported")
            if section_kind != 8:  # SHT_NOBITS has no file bytes.
                region(data, offset, size)
        tables = [s for s in self.sections if s[1] == 2]
        if len(tables) != 1:
            raise ValueError("expected a single static symbol table (unstripped ELF)")
        _, _, _, _, offset, size, link, _, _, stride = tables[0]
        if (stride != SYMBOL.size or size % stride or not size
                or link >= sn or self.sections[link][1] != 3):
            raise ValueError("invalid symbol or string table")
        strings = region(data, *self.sections[link][4:6])
        if not strings or strings[0] or strings[-1]:
            raise ValueError("invalid string table")
        self.symbols: dict[str, list[tuple[int, int, int]]] = {}
        self.mappings: dict[int, dict[int, set[str]]] = {}
        for start, addr, length, info, _, section in SYMBOL.iter_unpack(region(data, offset, size)):
            typ = info & 15
            if not section or (typ != 2 and (info != 0 or length)):
                continue
            end = strings.find(b"\0", start)
            if end <= start:
                # Defined STT_FUNC symbols must have names; unnamed non-function
                # symbols are irrelevant to this extraction.
                if typ == 2:
                    raise ValueError("invalid function name")
                continue
            name = strings[start:end].decode("utf-8")
            if typ == 2:
                self.symbols.setdefault(name, []).append((section, addr, length))
            elif (name[:2] in ("$a", "$t", "$d")
                  and (len(name) == 2 or name[2] == ".")):
                # AAELF32 uses these local NOTYPE symbols to distinguish code
                # and embedded data; their values are untagged virtual addresses
                # in linked executables.
                if section >= sn or section >= 0xff00:
                    raise ValueError("invalid mapping symbol section")
                _, _, _, base, _, span, *_ = self.sections[section]
                if not base <= addr <= base + span or addr % 2 and name[:2] != "$d":
                    raise ValueError("invalid mapping symbol address")
                self.mappings.setdefault(section, {}).setdefault(addr, set()).add(name[1])

    def extract(self, name: str) -> Function:
        matches = self.symbols.get(name, [])
        if len(matches) != 1:
            raise ValueError(f"expected one defined function {name!r}, found {len(matches)}")
        index, tagged_addr, length = matches[0]
        if index >= len(self.sections) or index >= 0xff00:
            raise ValueError("invalid function section")
        _, kind, flags, base, offset, size, *_ = self.sections[index]
        if kind != 1 or flags & 7 != 6 or flags & 0x800:
            raise ValueError("expected uncompressed read-only executable PROGBITS")
        if tagged_addr & 1 == 0:
            raise ValueError("function symbol does not identify Thumb mode")
        addr = tagged_addr & ~1
        if not length or length % 2 or base % 2:
            raise ValueError("expected nonempty, halfword-aligned code")
        end = addr + length
        if (not base <= addr < end <= base + size
                or base + size > ADDRESS_LIMIT):
            raise ValueError("function outside section")
        pos = offset + addr - base
        loads = [seg for seg in self.loads if seg[0] < end and addr < seg[1]]
        if len(loads) != 1:
            raise ValueError("expected one unambiguous load mapping")
        va, _, file_offset, filesz, perms = loads[0]
        if (perms & 7 != 5 or not va <= addr < end <= va + filesz
                or pos != file_offset + addr - va):
            raise ValueError("function does not match executable segment bytes")
        # Deliberately fail closed on known non-Thumb regions or unresolved
        # mapping boundaries rather than passing embedded literal pools as code.
        mappings = self.mappings.get(index, {})
        if mappings:
            preceding = [point for point in mappings if point <= addr]
            if not preceding or mappings[max(preceding)] != {"t"}:
                raise ValueError("function entry lacks unambiguous Thumb mapping")
            if any(kinds != {"t"} for point, kinds in mappings.items() if addr < point < end):
                raise ValueError("function includes non-Thumb mapping")
        # Linked ELF with preserved relocation records is outside this initial
        # trusted-ingestion scope; do not make assumptions about re-linking.
        if any(s[1] in (4, 9) and s[7] == index for s in self.sections):
            raise ValueError("relocation records target the function section")
        return Function(name, addr, pos, region(self.data, pos, length))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("symbol", help="one uniquely named defined Thumb function")
    args = parser.parse_args(argv)
    try:
        image = Image(args.elf.read_bytes())
        function = image.extract(args.symbol)
    except (OSError, ValueError) as error:
        print(json.dumps({"status": "unsupported", "reason": str(error)}, sort_keys=True))
        return 2
    print(json.dumps({"status": "extracted", "image_sha256": image.digest,
                      **function.metadata(), "code_hex": function.code.hex(),
                      "halfwords": function.halfwords()}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

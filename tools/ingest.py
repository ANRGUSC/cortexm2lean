"""Extract exact STT_FUNC bytes from static AArch64 ELF64 executables."""

from dataclasses import dataclass
from hashlib import sha256
from struct import Struct, iter_unpack

HEADER = Struct("<16sHHIQQQIHHHHHH")
PROGRAM = Struct("<IIQQQQQQ")
SECTION = Struct("<IIQQQQIIQQ")
SYMBOL = Struct("<IBBHQQ")


def region(data: bytes, offset: int, size: int) -> bytes:
    if offset + size > len(data):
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
                    size=len(self.code), code_sha256=sha256(self.code).hexdigest())

    def words(self) -> list[int]:
        return [word for word, in iter_unpack("<I", self.code)]


class Image:
    def __init__(self, data: bytes):
        self.data = data
        self.digest = sha256(data).hexdigest()
        ident, kind, arch, version, _, ph, sh, _, ehsize, pe, pn, se, sn, _ = (
            HEADER.unpack(region(data, 0, HEADER.size))
        )
        if ident[:7] != b"\x7fELF\x02\x01\x01" or arch != 183 or version != 1:
            raise ValueError("expected little-endian AArch64 ELF64")
        if kind != 2:
            raise ValueError("expected linked ET_EXEC, not a relocatable object or PIE")
        if (ehsize, pe, se) != (HEADER.size, PROGRAM.size, SECTION.size) or not sn or not pn:
            raise ValueError("missing or unsupported ELF tables")

        self.loads = []
        for entry in PROGRAM.iter_unpack(region(data, ph, pe * pn)):
            tag, flags, offset, addr, _, size, span, align = entry
            if tag in (2, 3):
                raise ValueError("dynamic executables are unsupported")
            if tag == 1:
                if size > span or addr + span > 2**64 or offset + size > len(data):
                    raise ValueError("invalid load segment")
                if align and (align & (align - 1) or (addr - offset) % align):
                    raise ValueError("invalid segment alignment")
                self.loads.append((addr, addr + span, offset, size, flags))

        self.sections = list(SECTION.iter_unpack(region(data, sh, se * sn)))
        tables = [s for s in self.sections if s[1] == 2]
        if len(tables) != 1:
            raise ValueError("expected a single static symbol table (unstripped ELF)")
        _, _, _, _, offset, size, link, _, _, stride = tables[0]
        if stride != SYMBOL.size or size % stride or link >= sn or self.sections[link][1] != 3:
            raise ValueError("invalid symbol or string table")
        strings = region(data, *self.sections[link][4:6])
        self.symbols = {}
        for start, info, _, section, addr, length in SYMBOL.iter_unpack(region(data, offset, size)):
            if info & 15 != 2 or not section:
                continue
            end = strings.find(b"\0", start)
            if end <= start:
                raise ValueError("invalid function name")
            name = strings[start:end].decode("utf-8")
            self.symbols.setdefault(name, []).append((section, addr, length))

    def extract(self, name: str) -> Function:
        matches = self.symbols.get(name, [])
        if len(matches) != 1:
            raise ValueError(f"expected one defined function {name!r}, found {len(matches)}")
        index, addr, length = matches[0]
        if index >= len(self.sections) or index >= 0xff00:
            raise ValueError("invalid function section")
        _, kind, flags, base, offset, size, *_ = self.sections[index]
        if kind != 1 or flags & 7 != 6 or flags & 0x800:
            raise ValueError("expected uncompressed read-only executable PROGBITS")
        if not length or addr % 4 or length % 4:
            raise ValueError("expected nonempty, word-aligned code")
        end = addr + length
        if not base <= addr < end <= base + size or offset + size > len(self.data):
            raise ValueError("function outside section")
        pos = offset + addr - base
        loads = [seg for seg in self.loads if seg[0] < end and addr < seg[1]]
        if len(loads) != 1:
            raise ValueError("expected one unambiguous load mapping")
        va, _, file_offset, filesz, perms = loads[0]
        if (perms & 3 != 1 or not va <= addr < end <= va + filesz
                or pos != file_offset + addr - va):
            raise ValueError("function does not match executable segment bytes")
        return Function(name, addr, pos, region(self.data, pos, length))

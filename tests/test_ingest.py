"""Self-contained benign ELF32 fixtures, including rejected input shapes."""
import contextlib
import io
import json
import struct
import tempfile
import unittest
from hashlib import sha256
from pathlib import Path

from tools.ingest import HEADER, PROGRAM, SECTION, SYMBOL, Image, main, region


# movs r0, #1; adds r0, #2. This is a byte extraction fixture, not an
# executable firmware image (no vector table or startup code).
CODE = bytes.fromhex("01200230")
BASE = 0x08000000
CODE_OFFSET = 0x100


def fixture(
    *,
    code=CODE,
    symbol_address=BASE | 1,
    symbol_size=None,
    mappings=((b"$t", BASE),),
    duplicate=False,
    writable=False,
    load_writable=False,
    load_offset=CODE_OFFSET,
    load_address=BASE,
    load_size=None,
    overlap=False,
    relocation=False,
    architecture=40,
    executable_type=2,
    elf_flags=0x05000000,
    version=1,
    ident=b"\x7fELF\x01\x01\x01" + bytes(9),
):
    """Minimal linked-style image with explicit symbols and load mapping."""
    symbol_size = len(code) if symbol_size is None else symbol_size
    load_size = len(code) if load_size is None else load_size
    strings = bytearray(b"\x00blink\x00")
    symbols = bytearray(SYMBOL.size)
    for name, value in mappings:
        offset = len(strings)
        strings += name + b"\x00"
        symbols += SYMBOL.pack(offset, value, 0, 0, 0, 1)
    symbols += SYMBOL.pack(1, symbol_address, symbol_size, 0x12, 0, 1)
    if duplicate:
        symbols += SYMBOL.pack(1, symbol_address, symbol_size, 0x12, 0, 1)

    data = bytearray(CODE_OFFSET)
    data += code
    sym_offset = len(data)
    data += symbols
    str_offset = len(data)
    data += strings
    while len(data) % 4:
        data.append(0)

    section_offset = len(data)
    data += bytes(SECTION.size)
    data += SECTION.pack(0, 1, 6 | writable, BASE, CODE_OFFSET, len(code), 0, 0, 2, 0)
    data += SECTION.pack(0, 2, 0, 0, sym_offset, len(symbols), 3, len(mappings)+1, 4, SYMBOL.size)
    data += SECTION.pack(0, 3, 0, 0, str_offset, len(strings), 0, 0, 1, 0)
    if relocation:
        data += SECTION.pack(0, 9, 0, 0, CODE_OFFSET, 0, 2, 1, 4, 8)
    data[:HEADER.size] = HEADER.pack(
        ident, executable_type, architecture, version, symbol_address, HEADER.size,
        section_offset, elf_flags, HEADER.size, PROGRAM.size, 2 if overlap else 1,
        SECTION.size, 5 if relocation else 4, 0,
    )
    segment = PROGRAM.pack(
        1, load_offset, load_address, load_address, load_size, load_size,
        5 | (2 if load_writable else 0), 1,
    )
    data[HEADER.size:HEADER.size + PROGRAM.size] = segment
    if overlap:
        data[HEADER.size + PROGRAM.size:HEADER.size + 2 * PROGRAM.size] = segment
    return bytes(data)


class IngestTests(unittest.TestCase):
    def test_extract_exact(self):
        raw = fixture()
        image = Image(raw)
        f = image.extract("blink")
        self.assertEqual(image.digest, sha256(raw).hexdigest())
        self.assertEqual(f.address, BASE)
        self.assertEqual(f.offset, CODE_OFFSET)
        self.assertEqual(f.name, "blink")
        self.assertEqual(f.code, CODE)
        self.assertEqual(f.halfwords(), [0x2001, 0x3002])
        self.assertEqual(f.metadata(), {
            "symbol": "blink",
            "address": hex(BASE),
            "offset": CODE_OFFSET,
            "size": len(CODE),
            "code_sha256": sha256(CODE).hexdigest(),
            "mode": "thumb",
        })

    def test_snapshot_before_hash_and_extract(self):
        raw = bytearray(fixture())
        image = Image(raw)
        raw[CODE_OFFSET] ^= 0xff
        self.assertNotEqual(image.digest, sha256(raw).hexdigest())
        self.assertEqual(image.extract("blink").code, CODE)

    def test_mapping_variations(self):
        for m in [(), ((b"$t.3", BASE),), ((b"$t", BASE), (b"$d", BASE+4))]:
            with self.subTest(m=m):
                self.assertEqual(Image(fixture(mappings=m)).extract("blink").code, CODE)

    def test_invalid_encodings(self):
        for kwargs in [
            {"architecture": 183}, {"architecture": 243},
            {"version": 2},
            {"executable_type": 1}, {"executable_type": 3},
            {"elf_flags": 0}, {"elf_flags": 0x05800000},
            {"ident": b"\x7fELF\x02\x01\x01" + bytes(9)},
            {"ident": b"\x7fELF\x01\x02\x01" + bytes(9)},
        ]:
            with self.subTest(kwargs=kwargs), self.assertRaises(ValueError):
                Image(fixture(**kwargs))

    def test_reject_unusable_symbol(self):
        for kwargs in [
            {"symbol_address": BASE},
            {"symbol_address": (BASE-2) | 1},
            {"symbol_address": (BASE+4) | 1},
            {"symbol_size": 0},
            {"symbol_size": 3},
            {"symbol_size": 6},
            {"duplicate": True},
        ]:
            with self.subTest(kwargs=kwargs), self.assertRaises(ValueError):
                Image(fixture(**kwargs)).extract("blink")
        with self.assertRaises(ValueError):
            Image(fixture()).extract("unlisted")

    def test_reject_bad_mappings(self):
        for m in [
            ((b"$a", BASE),), ((b"$d", BASE),), ((b"$t", BASE+2),),
            ((b"$t", BASE), (b"$d.7", BASE+2)),
            ((b"$t", BASE), (b"$a", BASE)),
            ((b"$t", BASE), (b"$a", BASE+2)),
        ]:
            with self.subTest(m=m), self.assertRaises(ValueError):
                Image(fixture(mappings=m)).extract("blink")

    def test_reject_unsafe_or_ambiguous_layout(self):
        for kwargs in [
            {"writable": True},
            {"load_writable": True},
            {"load_offset": CODE_OFFSET+2},
            {"load_address": BASE+2},
            {"load_size": 2},
            {"load_size": 0xffffffff},
            {"overlap": True},
            {"relocation": True},
        ]:
            with self.subTest(kwargs=kwargs), self.assertRaises(ValueError):
                Image(fixture(**kwargs)).extract("blink")

    def test_truncated_everywhere(self):
        raw = fixture()
        for i in range(len(raw)):
            with self.subTest(i=i), self.assertRaises(ValueError):
                Image(raw[:i])

    def test_region(self):
        raw = b"xyz"
        self.assertEqual(region(raw, 3, 0), b"")
        for offset, size in [(-1, 1), (0, -1), (4, 0), (2, 2)]:
            with self.subTest(offset=offset, size=size), self.assertRaises(ValueError):
                region(raw, offset, size)

    def test_section_index(self):
        raw = bytearray(fixture())
        # First function entry follows null and $t entries.
        symbol_position = CODE_OFFSET + len(CODE) + 2 * SYMBOL.size
        struct.pack_into("<H", raw, symbol_position + 14, 0xfff1)
        with self.assertRaises(ValueError):
            Image(bytes(raw)).extract("blink")

    def test_cli(self):
        with tempfile.TemporaryDirectory() as path:
            source = Path(path) / "test.elf"
            source.write_bytes(fixture())
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                status = main([str(source), "blink"])
            self.assertEqual(status, 0)
            result = json.loads(out.getvalue())
            self.assertEqual(result["status"], "extracted")
            self.assertEqual(result["code_hex"], CODE.hex())
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                status = main([str(source), "missing"])
            self.assertEqual(status, 2)
            self.assertEqual(json.loads(out.getvalue())["status"], "unsupported")


if __name__ == "__main__":
    unittest.main()

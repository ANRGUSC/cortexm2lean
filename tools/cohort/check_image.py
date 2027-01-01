#!/usr/bin/env python3
"""Compare an imported Lean image with its ELF, byte by byte: check_image.py LEAN_FILE ELF
Shares no code with the importer: it reads the ELF headers and the Lean text by itself.
If the Lean text has a `startData`, that list must be every writable section of the ELF, whole: none missing, none more,
none shorter, every byte as the load segment holds it. If this reader finds no such list for the ELF either, the importer's note that
says why there is none is accepted, word for word. Any other mention of `startData` is refused."""
import hashlib, re, struct, sys


START = 'the start data is not every writable section of the ELF'
# the line that the importer writes for an ELF without a usable list (`lean_start` there)
NOTE = r'\n-- No startData: (?:a writable section is thread-local|a writable section is not in one writable segment|writable sections overlap)\.\n'
CHUNK = r'⟨0x([0-9a-f]+)#32, (\d+), \[([^\]]*)\]⟩'


def chunks(body):
    """(address, size, bytes) of the chunks in the text of a Lean list, or None if something in it is no chunk or holds
    bytes beyond its size."""
    out = []
    for base, n, blocks in re.findall(CHUNK, body):
        n = int(n)
        got = b''.join(int(b, 16).to_bytes(1024, 'little') for b in re.findall(r'0x([0-9a-f]+)', blocks)).ljust(n, b'\0')
        if any(got[n:]):
            return None
        out.append((int(base, 16), n, got[:n]))
    return out if len(re.findall('⟨', body)) == len(out) and not re.sub(CHUNK, '', body).strip(' ,\n') else None


def start_data(elf, loads):
    """Every allocated, writable section that is not empty, in address order, with the bytes of its load segment.
    None if one of them is thread-local, not in exactly one writable segment, or overlaps another."""
    shoff, = struct.unpack_from('<I', elf, 32)
    size, count = struct.unpack_from('<HH', elf, 46)
    out = []
    for _, kind, flags, va, _, n, *_ in sorted((struct.unpack_from('<10I', elf, shoff + size * k) for k in range(count)), key=lambda h: h[3]):
        if flags & 3 != 3 or not n or kind == 0:
            continue
        home = [h for h in loads if h[2] <= va and va + n <= h[2] + h[5]]
        if flags & 0x400 or len(home) != 1 or not home[0][6] & 2 or out and va < out[-1][0] + out[-1][1]:
            return None
        _, off, base, _, filesz, memsz, *_ = home[0]
        out.append((va, n, elf[off:off + filesz].ljust(memsz, b'\0')[va - base:va - base + n]))
    return out


def check(lean_text, elf):
    get = lambda pat: re.search(pat, lean_text, re.S).group(1)
    if get(r'sha256 := "([0-9a-f]{64})"') != hashlib.sha256(elf).hexdigest():
        return 'the hash is not that of the ELF'
    if elf[:6] != b'\x7fELF\x01\x01' or struct.unpack_from('<HH', elf, 16) != (2, 40):
        return 'not an ARM executable'
    entry, phoff = struct.unpack_from('<II', elf, 24)
    if int(get(r'entry := 0x([0-9a-f]+)#32'), 16) | 1 != entry:
        return 'the entry differs'
    size, count = struct.unpack_from('<HH', elf, 42)
    loads = [h for h in (struct.unpack_from('<8I', elf, phoff + size * k) for k in range(count)) if h[0] == 1]
    seen = 0
    for field, writable in (('code', 0), ('data', 2)):
        body = get(field + r' := \[(.*?)\]\n')
        for base, n, blocks in re.findall(r'⟨0x([0-9a-f]+)#32, (\d+), \[([^\]]*)\]⟩', body):
            base, n = int(base, 16), int(n)
            got = b''.join(int(b, 16).to_bytes(1024, 'little') for b in re.findall(r'0x([0-9a-f]+)', blocks)).ljust(n, b'\0')
            if any(got[n:]):
                return f'bytes beyond the size of the range at {base:#x}'
            home = [h for h in loads if h[2] <= base and base + n <= h[2] + h[5]]
            if len(home) != 1 or home[0][6] & 2 != writable:
                return f'the range at {base:#x} is not in one segment with this permission'
            _, off, va, _, filesz, memsz, *_ = home[0]
            want = (elf[off:off + filesz].ljust(memsz, b'\0'))[base - va:base - va + n]
            if got[:n] != want:
                return f'the bytes at {base:#x} differ'
            seen += n
        if len(re.findall('⟨', body)) != len(re.findall(r'⟨0x[0-9a-f]+#32, \d+, \[[^\]]*\]⟩', body)):
            return 'unread range'
    defs = re.findall(r'\bstartData\b', lean_text)
    if defs:  # the list is compared as a whole; the number of bytes that agree stays that of the image
        m = re.search(r'\ndef startData : List Chunk := \[(.*?)\]\n', lean_text, re.S)
        got = chunks(m.group(1)) if m and len(defs) == 1 else None
        want = start_data(elf, loads)
        noted = want is None and len(defs) == 1 and re.search(NOTE, lean_text)
        if not noted and (got is None or got != want):
            return START
    return seen


if __name__ == '__main__':
    r = check(open(sys.argv[1], encoding='utf-8').read(), open(sys.argv[2], 'rb').read())
    print(f'{r} bytes agree' if isinstance(r, int) else 'FAIL ' + r)
    sys.exit(isinstance(r, str))

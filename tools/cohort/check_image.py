#!/usr/bin/env python3
"""Compare an imported Lean image with its ELF, byte by byte: check_image.py LEAN_FILE ELF
Shares no code with the importer: it reads the ELF headers and the Lean text by itself."""
import hashlib, re, struct, sys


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
    return seen


if __name__ == '__main__':
    r = check(open(sys.argv[1], encoding='utf-8').read(), open(sys.argv[2], 'rb').read())
    print(f'{r} bytes agree' if isinstance(r, int) else 'FAIL ' + r)
    sys.exit(isinstance(r, str))

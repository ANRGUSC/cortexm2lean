"""Every 16-bit word and a sample of 32-bit words: the Lean decoder accepts a word exactly if a form of the
profile owns it and it is neither UNDEFINED nor UNPREDICTABLE. Usage: check_decode.py THUMB [WORDS]"""
import random, subprocess, sys, tempfile
from forms import Profile

def main(thumb, count):
    failed = False
    for name in ('v6m', 'v7m'):
        p, rng = Profile(name), random.Random('decode:' + name)
        wide = [rng.randrange(0xE800, 0x10000) << 16 | rng.getrandbits(16) for _ in range(count // 2)]
        for f in p.forms:                                  # half of the sample inside the forms
            if f['width'] == 32:
                for _ in range(count // 2 // 146):
                    m, v = rng.choice(f['pairs'])
                    w = v | rng.getrandbits(32) & ~m & 0xFFFFFFFF
                    if rng.random() < .1: w ^= 1 << rng.randrange(32)
                    if w >> 16 >= 0xE800: wide.append(w)
        with tempfile.NamedTemporaryFile('w', suffix='.txt') as t:
            t.write('\n'.join(f'{w:x}' for w in [*range(0x10000), *wide]) + '\n'); t.flush()
            got = subprocess.run([thumb, 'accept', name, t.name], check=True, capture_output=True, text=True).stdout.strip()
        assert len(got) == 0x10000 + len(wide)
        want = [w < 0xE800 and p.legal(w, 16) for w in range(0x10000)] + [p.legal(w, 32) for w in wide]
        diff = [(w, g) for w, g, e in zip([*range(0x10000), *wide], got, want) if (g == '1') != e]
        print(f'{name}: 65536 halfwords ({sum(want[:0x10000])} accepted), {len(wide)} words '
              f'({sum(want[0x10000:])} accepted), {len(diff)} differences')
        for w, g in diff[:30]:
            f = p.owner(w, 16 if w < 0x10000 else 32); print(f'  {w:08x} model {g} form {f and f["id"]}')
        failed |= bool(diff)
    return failed

if __name__ == '__main__':
    sys.exit(main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 300000))

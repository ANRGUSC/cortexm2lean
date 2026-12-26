"""The cohort importer on small images built here, and the separate byte checker.
Needs clang, ld.lld, capstone and pyelftools; the frozen cohort itself is not needed."""
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools/cohort'))
CLANG = os.environ.get('CLANG', '/usr/bin/clang')
LLD = os.environ.get('LLD', '/usr/bin/ld.lld')
try:
    import capstone  # noqa: F401
    import elftools  # noqa: F401
    READY = bool(shutil.which(CLANG) and shutil.which(LLD))
except ImportError:
    READY = False

C = r'''
typedef unsigned u32;
extern u32 absent(u32);
static volatile u32 seen = 7;
static const u32 squares[4] = {0, 1, 4, 9};
__attribute__((noinline)) static u32 inc(u32 x) { return x + seen; }
__attribute__((noinline)) static u32 dec(u32 x) { return x - squares[x & 3]; }
static u32 (*const table[2])(u32) = {inc, dec};
u32 plain(u32 x) { return x + 1; }
u32 calls(u32 x) { return table[x & 1](x) * 3; }
u32 jumps(u32 k, u32 x) {
  switch (k) { case 0: return inc(x); case 1: return x * 5; case 2: return x ^ 77; case 3: return dec(x); case 4: return x >> 3;
    case 5: return x - 9; case 6: return ~x; default: return 0; } }
u32 lost(u32 x) { return x ? absent(x) : 0; }
void wild(void) { __asm__ volatile("mov pc, r0"); }
'''


@unittest.skipUnless(READY, 'needs clang, ld.lld, capstone and pyelftools')
class ImporterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.dir = pathlib.Path(cls.tmp.name)
        # a stand-in instruction list: everything but SVC
        for p in ('armv6m', 'armv7m'):
            (cls.dir / f'{p}.json').write_text(json.dumps({'forms': [
                {'id': 'N', 'width': 16, 'encoding': [{'mask': '0x0', 'match': '0x0'}], 'except': [{'mask': '0xff00', 'match': '0xdf00'}]},
                {'id': 'W', 'width': 32, 'encoding': [{'mask': '0x0', 'match': '0x0'}]}]}))
        cls.env = mock.patch.dict(os.environ, {'CC2LEAN_PROFILES': str(cls.dir), 'CC2LEAN_COHORT': os.environ.get('CC2LEAN_COHORT', str(cls.dir))})
        cls.env.start()  # for these tests only
        (cls.dir / 't.c').write_text(C + 'void host(void) { __asm__ volatile("svc 0"); }\n')

    @classmethod
    def tearDownClass(cls):
        cls.env.stop()
        cls.tmp.cleanup()

    def image(self, profile, entry):
        import importer
        obj, elf = self.dir / f'{profile}.o', self.dir / f'{profile}-{entry}.elf'
        target = {'armv6m': 'thumbv6m-none-eabi', 'armv7m': 'thumbv7m-none-eabi'}[profile]
        subprocess.run([CLANG, f'--target={target}', '-Os', '-ffreestanding', '-c', self.dir / 't.c', '-o', obj], check=True)
        subprocess.run([LLD, '-static', '--gc-sections', '-T', ROOT / 'bench/image.ld', '-e', entry, f'--defsym=absent={importer.ABSENT:#x}',
                        obj, '-o', elf], check=True)
        im = importer.Image(elf, profile).explore()
        return im, im.summary(), elf

    def refused(self, profile, entry):
        import importer
        with self.assertRaises(importer.Refused) as e:
            self.image(profile, entry)
        return e.exception.cause

    def test_reach(self):
        for p in ('armv6m', 'armv7m'):
            with self.subTest(p):
                im, s, _ = self.image(p, 'plain')
                self.assertEqual((s['functions'], len(s['ranges'])), (1, 1))
                im, s, _ = self.image(p, 'calls')
                self.assertEqual(s['indirect_targets'], ['inc', 'dec'])
                self.assertEqual(s['functions'], 3)
                self.assertEqual([r['size'] for r in s['ranges'] if r['writable']], [4])
                im, s, _ = self.image(p, 'jumps')
                self.assertEqual(s['jump_tables'], 1)
                self.assertGreaterEqual(len(set(next(iter(im.tables.values())))), 7)

    def test_refusals(self):
        for p in ('armv6m', 'armv7m'):
            with self.subTest(p):
                self.assertEqual(self.refused(p, 'lost'), 'missing symbol')
                self.assertEqual(self.refused(p, 'wild'), 'unresolved indirect jump')
                self.assertEqual(self.refused(p, 'host'), 'unsupported instruction')

    def test_byte_check(self):
        import check_image
        import importer
        im, s, elf = self.image('armv7m', 'calls')
        text, data = importer.lean_module(im, s, 'T'), elf.read_bytes()
        self.assertEqual(check_image.check(text, data), sum(r['size'] for r in s['ranges']))
        self.assertIsInstance(check_image.check(text.replace('0x', '0x1', 1), data), str)
        k = text.index('[0x') + 4
        self.assertIsInstance(check_image.check(text[:k] + ('1' if text[k] != '1' else '2') + text[k + 1:], data), str)
        self.assertIsInstance(check_image.check(text, data[:-1] + bytes([data[-1] ^ 1])), str)


if __name__ == '__main__':
    unittest.main()

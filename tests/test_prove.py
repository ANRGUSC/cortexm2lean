"""The proof tool: a theorem about no input doesn't count, limits are enforced, the image is compared with the ELF."""
import json, pathlib, shutil, subprocess, sys, tempfile, unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
EX = ROOT / 'examples/functions'
try:
    from tools.prove import core
    READY = bool(shutil.which('lean')) and (ROOT / '.lake/build/lib/lean/CortexM/Prove.olean').exists()
except ImportError:  # no capstone or pyelftools
    READY = False


@unittest.skipUnless(READY, 'needs Lean, the built library, capstone and pyelftools')
class Prove(unittest.TestCase):
    def tool(self, contract, *more):
        with tempfile.TemporaryDirectory() as t:
            c = pathlib.Path(t) / 'c.lean'
            c.write_text(contract)
            r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', EX / 'elf/clamp_u32-armv7m.elf', '--profile', 'armv7m', '--signature',
                                EX / 'contracts/clamp_u32.json', '--contract', c, '--name', 'clamp_u32.contract', '--out', t, *more],
                               cwd=ROOT, capture_output=True, text=True)
            last = r.stdout.strip().split('\n')[-1]
            return r.returncode, json.loads(last[:last.rindex('}') + 1]), r.stdout

    def test_proof_and_witness(self):
        text = (EX / 'contracts/clamp_u32.lean').read_text()
        for more in ((), ('--witness', '{"scalars": [5, 1, 3], "regions": []}')):
            rc, row, _ = self.tool(text, *more)
            self.assertEqual((rc, row['label'], row['callable'], row['bytes_checked'] > 0), (0, 'unconditional', True, True))

    def test_theorem_about_nothing(self):
        text = (EX / 'contracts/clamp_u32.lean').read_text().replace('lo.toNat ≤ hi.toNat', 'lo.toNat ≤ hi.toNat && hi.toNat < lo.toNat')
        text = '\n'.join(x for x in text.split('\n') if not x.startswith('theorem witness'))
        rc, row, _ = self.tool(text)
        self.assertEqual((rc, row['label'], row.get('cause')), (1, 'inconclusive', core.EMPTY))

    def test_memory_limit(self):
        was, core.LIMIT_MB = core.LIMIT_MB, 200
        try:
            _, _, peak, why = core.lean([EX / 'generated/clamp_u32_armv7m/Theorem.lean'], [ROOT / '.lake/build/lib/lean'], 60)
        finally:
            core.LIMIT_MB = was
        self.assertEqual(why, 'memory limit')


if __name__ == '__main__':
    unittest.main()

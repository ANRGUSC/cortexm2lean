"""The scorecard page, the README's table and the version number agree with their sources."""
import json, pathlib, re, subprocess, sys, tomllib, unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]


class Scorecard(unittest.TestCase):
    def test_pages_match_the_evidence(self):
        r = subprocess.run([sys.executable, ROOT / 'bench/scorecard.py', '--check'], capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_numbers_of_the_page(self):
        """Counted here again, straight from the evidence."""
        load = lambda f: json.loads((ROOT / 'evidence' / f).read_text())
        cohort, proofs, forms = load('cohort-dev.json'), load('proofs-dev.json'), load('instruction-coverage.json')
        page = (ROOT / 'docs/scorecard.md').read_text()
        for p, name in (('armv6m', 'ARMv6-M'), ('armv7m', 'ARMv7-M')):
            cells = [c.strip() for c in re.search(rf'^\| \*\*{name}\*\* \|(.*)\|$', page, re.M).group(1).split('|')]
            fs = cohort['functions'][p]
            proved = sum(f['label'] == 'unconditional' for f in proofs['functions'][p].values())
            self.assertEqual((len(fs), len(proofs['functions'][p])), (50, 50))
            self.assertTrue(cells[0].startswith(f"{forms['profiles'][p]['forms_with_64_agreeing_vectors']}/{forms['profiles'][p]['forms']} "))
            self.assertTrue(cells[2].startswith(f"{sum(f['import'] for f in fs.values())}/50 "))
            self.assertTrue(cells[3].startswith(f"{sum(f['agree'] == 200 for f in fs.values())}/50 "))
            self.assertTrue(cells[4].startswith(f'{proved}/50 '))
            self.assertTrue(cells[7].startswith(f'{200 * proved}/10000 '))

    def test_release_notes_label_development_results(self):
        notes = subprocess.check_output([sys.executable, ROOT / 'tools/release_notes.py'], text=True)
        readme = (ROOT / 'README.md').read_text()
        table = readme.split('<!-- results -->', 1)[1].split('<!-- end of results -->', 1)[0].strip()
        self.assertIn(f'\nResults on the development set:\n\n{table}\n', notes)

    def test_development_scope(self):
        data = json.loads((ROOT / 'evidence/scorecard-dev.json').read_text())
        self.assertEqual((data['side'], data['held_out']), ('development', 'excluded'))
        for name in ('README.md', 'docs/scorecard.md'):
            with self.subTest(name=name):
                self.assertIn('This scorecard excludes the held-out evaluation.', (ROOT / name).read_text())

    def test_one_version(self):
        v = tomllib.loads((ROOT / 'lakefile.toml').read_text())['version']
        self.assertIn(f'\n## {v}', (ROOT / 'CHANGELOG.md').read_text())
        self.assertNotIn('version =', (ROOT / 'pyproject.toml').read_text())


if __name__ == '__main__':
    unittest.main()

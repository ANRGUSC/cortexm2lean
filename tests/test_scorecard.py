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
            # the class of scorecard v1.1 stands in the table of labels and in the README, never in measure 4
            start = sum(f['label'] == 'start-data' for f in proofs['functions'][p].values())
            head, row = (re.search(rf'^\| {x} \|(.*)\|$', page, re.M).group(1).split('|') for x in ('Profile \\| unconditional', name + ' \\| \\d+'))
            self.assertEqual((head[0].strip(), int(row[0])), ('start-data', start))

    def test_a_new_label_is_counted_apart(self):
        """A `start-data` row adds nothing to measures 4 and 6, and its label is no cause."""
        sys.path.insert(0, str(ROOT / 'bench'))
        import scorecard
        man = {'images': {'armv7m': {'F1': {}, 'F2': {}}}}
        rows = {'F1': {'label': 'unconditional'}, 'F2': {'label': 'start-data', 'any_data': 'contract goal not solved'}}
        got = scorecard.functions('armv7m', None, {'functions': {'armv7m': rows}}, man)
        self.assertEqual({k: (v['label'], v['admitted'], v['cause']) for k, v in got.items()}, {'F1': ('unconditional', 200, ''), 'F2': ('start-data', 0, '')})
        self.assertNotIn('start-data', scorecard.OPEN)

    def test_one_version(self):
        v = tomllib.loads((ROOT / 'lakefile.toml').read_text())['version']
        self.assertIn(f'\n## {v}', (ROOT / 'CHANGELOG.md').read_text())
        self.assertNotIn('version =', (ROOT / 'pyproject.toml').read_text())


if __name__ == '__main__':
    unittest.main()

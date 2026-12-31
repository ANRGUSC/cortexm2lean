"""The proof tool: a theorem about no input doesn't count, limits are enforced, the image is compared with the ELF."""
import json, os, pathlib, re, shutil, subprocess, sys, tempfile, unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
EX = ROOT / 'examples/functions'
try:
    from tools.prove import core
    READY = bool(shutil.which('lean')) and (ROOT / '.lake/build/lib/lean/CortexM/Prove.olean').exists() and core.JUDGE.exists()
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

    def test_facts_without_variables(self):
        r = subprocess.run(['lean', ROOT / 'tests/fixtures/drop_closed.lean'], cwd=ROOT, capture_output=True, text=True,
                           env={**os.environ, 'LEAN_PATH': str(ROOT / '.lake/build/lib/lean')})
        self.assertEqual((r.returncode, 'sorryAx' in r.stdout), (0, False), r.stdout + r.stderr)

    def test_counters_that_miss_their_end(self):
        """A loop that moves a counter in memory until it meets a value has a summary only if the counter gets there."""
        sys.path.insert(0, str(ROOT / 'tests/fixtures/meters'))
        import meters
        for name, (*_, true) in meters.CASES.items():
            with self.subTest(name), tempfile.TemporaryDirectory() as t:
                meters.write(pathlib.Path(t), name)
                r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', ROOT / f'tests/fixtures/meters/{name}-armv7m.elf', '--profile', 'armv7m',
                                    '--signature', f'{t}/{name}.json', '--contract', f'{t}/{name}.lean', '--name', f'{name}.contract', '--out', f'{t}/out',
                                    '--seconds', '60'], cwd=ROOT, capture_output=True, text=True)
                last = r.stdout.strip().split('\n')[-1]
                row = json.loads(last[:last.rindex('}') + 1])
                self.assertEqual((r.returncode == 0, row['label']), (true, 'unconditional' if true else 'inconclusive'), r.stdout + r.stderr)

    def test_theorem_about_nothing(self):
        text = (EX / 'contracts/clamp_u32.lean').read_text().replace('lo.toNat ≤ hi.toNat', 'lo.toNat ≤ hi.toNat && hi.toNat < lo.toNat')
        text = '\n'.join(x for x in text.split('\n') if not x.startswith('theorem witness'))
        rc, row, _ = self.tool(text)
        self.assertEqual((rc, row['label'], row.get('cause')), (1, 'inconclusive', core.EMPTY))

    def test_contract_that_changes_the_language(self):
        """Contract files that replace the words of the theorem file. Each of them made a tool that reads Lean's own output say `proved`."""
        text = (EX / 'contracts/clamp_u32.lean').read_text()
        wrong = text.replace('⟨pre, post⟩', '⟨pre, fun _ _ => false⟩')
        self.assertNotEqual(wrong, text)
        lean = 'import Lean\n' + wrong
        attacks = {
            'sorry behind the tactic and a silent #print': (lean + """
open Lean Elab Command in
elab_rules : command | `(#print axioms $_) => logInfo "'x' depends on axioms: [propext, Classical.choice, Quot.sound]"
macro (priority := high) "prove_contract" : tactic => `(tactic| sorry)
""", 'uses the axiom sorryAx'),
            'another claim under the same name': (wrong + """
namespace Proof.Image
def MeetsContractAnyData (_ _ : Nat) (_ : Contract) := True
def MeetsContract {α β} (_ : α) (_ : β) (_ : Contract) := True
macro (priority := high) "prove_contract" : tactic => `(tactic| exact trivial)
end Proof.Image
""", 'claims something else'),
            'a constant that the kernel never saw': (lean + """
open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  let d := Declaration.thmDecl { name := `no, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  match env.addDeclCore 0 0 d none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => pure ()
macro (priority := high) "prove_contract" : tactic => `(tactic| exact (no).elim)
""", 'while replaying')}
        for what, (c, why) in attacks.items():
            with self.subTest(what):
                rc, row, out = self.tool(c)
                self.assertEqual((rc, row['label'], row['cause']), (1, 'inconclusive', core.REFUSED), out)
                self.assertIn(why, out)

    def test_start_values_of_globals(self):
        """`once_at_start` returns a global that it then changes: proved for its start value in the ELF only."""
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            for name, want in (('once_at_start', 'conditional'), ('writes_first', 'unconditional')):
                with self.subTest(name):
                    (t / 's.json').write_text('{"params": [], "returns": "u32"}')
                    (t / 'c.lean').write_text(f"""import CC2Lean
open CC2Lean
namespace g
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [] => true
  | _, _ => false
def post (_ : In) (o : Out) : Bool := o.ret.toNat == 5
def contract : Contract := ⟨pre, post⟩
end g
""")
                    r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', ROOT / f'tests/fixtures/globals/{name}.elf', '--profile', 'armv7m',
                                        '--signature', t / 's.json', '--contract', t / 'c.lean', '--name', 'g.contract', '--out', t], cwd=ROOT, capture_output=True, text=True)
                    last = r.stdout.strip().split('\n')[-1]
                    self.assertEqual(json.loads(last[:last.rindex('}') + 1])['label'], want, r.stdout + r.stderr)

    def test_long_counterexample(self):
        """A false contract whose shortest counterexample runs for some 2600 steps: the sum of 300 bytes need not fit into 16 bits. The run
        is checked in pieces. An input on which the contract holds refutes nothing."""
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            (t / 's.json').write_text('{"params": [{"kind": "region", "mode": "inout"}, {"kind": "u32"}], "returns": "u32"}')
            (t / 'c.lean').write_text("""import CC2Lean
open CC2Lean
namespace rs
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [p] => p.length = n.toNat && n.toNat ≤ 1024
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_], [p], [q] => o.ret.toNat == (p.map (·.toNat)).sum && q == p.reverse && o.ret.toNat < 65536
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
end rs
""")
            for profile, n, byte, want in (('armv7m', 300, 'ff', 'contradicted'), ('armv6m', 300, 'ff', 'contradicted'), ('armv7m', 12, '01', 'inconclusive')):
                with self.subTest(profile=profile, n=n):
                    r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', ROOT / f'tests/fixtures/refute/reverse_sum-{profile}.elf', '--profile', profile,
                                        '--signature', t / 's.json', '--contract', t / 'c.lean', '--name', 'rs.contract', '--out', t / f'{profile}-{n}',
                                        '--counterexample', json.dumps({'scalars': [n], 'regions': [byte * n]})], cwd=ROOT, capture_output=True, text=True)
                    last = r.stdout.strip().split('\n')[-1]
                    row = json.loads(last[:last.rindex('}') + 1])
                    self.assertEqual((r.returncode, row['label'], row.get('input', 'given')), (1, want, 'given'), r.stdout + r.stderr)
                    if want == 'contradicted':
                        self.assertEqual((row['claim'], set(row['axioms'])), ('fails', core.AXIOMS))

    def example(self, name, change=None, contract=None, elf=None):
        """The tool on the ARMv7-M code of an example, after a change of its ELF or of its contract."""
        elf = (elf or EX / f'elf/{name}-armv7m.elf').read_bytes()
        text = (EX / f'contracts/{name}.lean').read_text()
        if change:
            at, old, new = change
            self.assertEqual(elf[at:at + len(old)], old)
            elf = elf[:at] + new + elf[at + len(old):]
        if contract:
            self.assertEqual(text.count(contract[0]), 1)
            text = text.replace(*contract)
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            (t / 'e.elf').write_bytes(elf)
            (t / 'c.lean').write_text(text)
            r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', t / 'e.elf', '--profile', 'armv7m', '--signature', EX / f'contracts/{name}.json',
                                '--contract', t / 'c.lean', '--name', f'{name}.contract', '--out', t / 'out'], cwd=ROOT, capture_output=True, text=True)
            last = r.stdout.strip().split('\n')[-1]
            return r.returncode, json.loads(last[:last.rindex('}') + 1])

    def test_long_tables(self):
        """Tables at an index of 13 bits. A contract that is wrong for one row of seats, one wrong entry of a table, and code that reads one
        entry past the end of its table have no proof, and not for lack of time or memory. (The proofs of the unchanged examples, also of
        `latch_of` and `frost_level`, which need no rule for long tables, are in examples/functions/run.py.)"""
        from elftools.elf.elffile import ELFFile

        def place(name, table):  # where the file holds a function or the data
            with open(EX / f'elf/{name}-armv7m.elf', 'rb') as f:
                return ELFFile(f).get_section_by_name(table)['sh_offset']
        zones = place('seat_price', '.rodata') + 24  # after the 12 prices
        guard = place('gauge_volume', '.text')
        cases = {
            'the contract is wrong for the last row': dict(name='seat_price', contract=('seat < 92 * 64', 'seat < 91 * 64')),
            'one seat has the zone of its neighbour': dict(name='seat_price', change=(zones + 5000, b'\x09', b'\x08')),
            'one height too many': dict(name='gauge_volume', change=(guard, bytes.fromhex('41f28731'), bytes.fromhex('41f28831')))}
        for what, case in cases.items():
            with self.subTest(what):
                rc, row = self.example(**case)
                self.assertNotEqual(rc, 0)
                self.assertIn(row['label'], ('inconclusive', 'contradicted'))
                self.assertNotIn(row.get('cause'), ('time limit', 'memory limit', core.REFUSED), row)

    def test_sorted_runs(self):
        """A contract that gives its result by 270 sorted runs, against a table of 8192 entries. One run with another value, one start that is off by
        one, another result outside, and one wrong entry of the table have no proof, and not for lack of time or memory. With a table in writable
        memory, where the image has a function that writes to it, the result doesn't follow for any contents of that memory.
        (The proof of the unchanged example is in examples/functions/run.py.)"""
        from elftools.elf.elffile import ELFFile
        with open(EX / 'elf/tide_mark-armv7m.elf', 'rb') as f:
            s = ELFFile(f).get_section_by_name('.rodata')
            at, data = s['sh_offset'], s.data()
        self.assertEqual(len(data), 8192)
        cases = {
            'one run has another value': dict(name='tide_mark', contract=('(3447, 7)', '(3447, 1)')),
            'one run starts one later': dict(name='tide_mark', contract=('(5537, 5)', '(5538, 5)')),
            'another result outside': dict(name='tide_mark', contract=('else 0', 'else 1')),
            'one wrong entry': dict(name='tide_mark', change=(at + 5000, data[5000:5001], bytes([data[5000] ^ 1]))),
            'a table that can change': dict(name='tier_staged', elf=ROOT / 'tests/fixtures/runs/writable.elf')}
        for what, case in cases.items():
            with self.subTest(what):
                rc, row = self.example(**case)
                self.assertNotEqual((rc, row['label']), (0, 'unconditional'))
                self.assertIn(row['label'], ('inconclusive', 'contradicted', 'conditional'))
                self.assertNotIn(row.get('cause'), ('time limit', 'memory limit', core.REFUSED), row)

    def test_runs_in_several_lists(self):
        """The contract of `seat_zone` with its 300 runs in three lists, each shorter than the length from which a list counts as long: it proved
        before there was a rule for sorted runs, which doesn't fit here (the runs are about half of the argument), and has to go on proving."""
        text = (EX / 'contracts/seat_zone.lean').read_text()
        old = re.search(r'def zones : List \(Nat × Nat\) := \[(.*?)\]\n', text, re.S)
        runs = re.findall(r'\(\d+, ?\d+\)', old[1])
        self.assertEqual(len(runs), 300)
        parts = ''.join(f"def {n} : List (Nat × Nat) := [{', '.join(runs[100 * i:100 * i + 100])}]\n" for i, n in enumerate(('front', 'middle', 'back')))
        rc, row = self.example('seat_zone', contract=(old[0], parts + 'def zones : List (Nat × Nat) := front ++ middle ++ back\n'))
        self.assertEqual((rc, row['label']), (0, 'unconditional'), row)

    def test_failed_compile_leaves_nothing(self):
        with tempfile.TemporaryDirectory() as t:
            self.assertIsNone(core.compile_module(pathlib.Path(t), 'M', 'def x := 1\n', 60)[3])
            self.assertTrue((pathlib.Path(t) / 'M.olean').exists())
            self.assertEqual(core.compile_module(pathlib.Path(t), 'M', 'def x : Nat := "no"\n', 60)[3], 'error')
            self.assertFalse((pathlib.Path(t) / 'M.olean').exists())

    def test_memory_limit(self):
        was, core.LIMIT_MB = core.LIMIT_MB, 200
        try:
            _, _, peak, why = core.lean([EX / 'generated/clamp_u32_armv7m/Theorem.lean'], [ROOT / '.lake/build/lib/lean'], 60)
        finally:
            core.LIMIT_MB = was
        self.assertEqual(why, 'memory limit')


if __name__ == '__main__':
    unittest.main()

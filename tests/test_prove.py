"""The proof tool: a theorem about no input doesn't count, limits are enforced, the image is compared with the ELF."""
import hashlib, json, os, pathlib, re, shutil, struct, subprocess, sys, tempfile, unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
EX = ROOT / 'examples/functions'
FERRY = ROOT / 'tests/fixtures/startdata'
PROFILES = ('armv6m', 'armv7m')
REACHED = 'premise: start values of the ranges that this function reaches, not of every writable section'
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

    def globals_files(self, t, value=5, param=False, more=''):
        """Signature and contract of a function that must return `value`, or its argument plus `value`."""
        (t / 's.json').write_text('{"params": [%s], "returns": "u32"}' % ('{"kind": "u32"}' if param else ''))
        (t / 'c.lean').write_text(f"""import CC2Lean
open CC2Lean
namespace g
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [{'_' if param else ''}], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [{'x' if param else ''}], [] => o.ret.toNat == {f'(x.toNat + {value}) % 2 ^ 32' if param else value}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end g
{more}""")

    def globals_tool(self, elf, profile, t, *args, **contract):
        """The tool on such a function. Returns exit code, row and output."""
        self.globals_files(t, **contract)
        r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', elf, '--profile', profile, '--signature', t / 's.json', '--contract', t / 'c.lean',
                            '--name', 'g.contract', '--out', t, *args], cwd=ROOT, capture_output=True, text=True)
        out = r.stdout + r.stderr
        self.assertIn('}', r.stdout, out)
        last = r.stdout.strip().split('\n')[-1]
        return r.returncode, json.loads(last[:last.rindex('}') + 1]), out

    def test_start_values_of_globals(self):
        """`once_at_start` returns a global that it then changes: proved from the start data of the image only (scorecard v1.1; the label was
        `conditional` before the class existed). `writes_first` needs no start value."""
        for name, want in (('once_at_start', (1, 'start-data')), ('writes_first', (0, 'unconditional'))):
            with self.subTest(name), tempfile.TemporaryDirectory() as t:
                rc, row, out = self.globals_tool(ROOT / f'tests/fixtures/globals/{name}.elf', 'armv7m', pathlib.Path(t))
                self.assertEqual((rc, row['label']), want, out)

    def judged(self, t, attempt, thms):
        return core.judge(t, 'Proof.Image', 'Proof.Contract', 'g.contract', attempt, thms, core.fingerprint(t, 'Proof.Image'))

    def test_start_data(self):
        """The class `start-data` is one statement: the claim for any data plus the premise that the generated list of every writable section
        holds its start values. Whatever else is proved is `conditional`, and the judge says why. The seats of the ferry share a section
        with words that no code names, so the premise is about more than the function reaches."""
        import importer  # tools/cohort is on the path through tools.prove.core
        for profile in PROFILES:
            elf = FERRY / f'free_seats-{profile}.elf'
            im = importer.Image(elf, profile).explore()
            self.assertGreater(sum(n for _, n in im.start_data()), sum(r['size'] for r in im.summary()['ranges'] if r['writable']))
            with self.subTest(profile), tempfile.TemporaryDirectory() as t:
                t = pathlib.Path(t)
                rc, row, out = self.globals_tool(elf, profile, t, value=9)
                self.assertEqual((rc, row['label'], row['claim'], row['callable'], bool(row['any_data'])), (1, 'start-data', 'meets start data', True, True), out)
                self.assertNotIn('start', row)
                start, meets, witness = [(f'Proof.Image_{n}', f'Proof.Image.{n}') for n in ('start', 'meets')] + [('Proof.Image_callable_start', 'Proof.Image.callable')]
                rows = lambda got: [r[:4] for r in got]
                got, o, _ = self.judged(t, 'prove', [start, meets, witness])
                self.assertEqual(rows(got), [('meets start data', 'data', 'start-data', '-'), ('meets', 'data', '-', '-'),
                                             ('callable start data', 'data', '-', '-')], o)
                nothing = 'these theorems give no label for this attempt'
                for attempt, thms, want in (
                        ('prove', [start, meets], ('refused', nothing)),            # without the witness
                        ('refute', [start, meets, witness], ('refused', nothing)),  # not a refutation
                        ('prove', [meets, witness], ('refused', nothing)),          # the older claim needs the older witness
                        ('prove', [witness], ('refused', nothing))):
                    got, o, _ = self.judged(t, attempt, thms)
                    self.assertEqual(got[0][2:4], want, o)
                if profile == 'armv7m':
                    self.hand_made(t, start, meets, witness)

    def hand_made(self, t, start, meets, witness):
        """Theorems that follow from the tool's own but have another premise."""
        other, extra = 'premise: a list that is not the generated start data', 'premise: hypotheses in front of the claim'
        claim = 'MeetsContractStartData image {} signature g.contract'
        hand = {
            'the ranges that the function reaches': (f"theorem t : {claim.format('image.data')} :=\n  MeetsContract.startData (by decide +kernel) meets", 'meets other data', other),
            'one section of two': (f"theorem t (h : {claim.format('(startData.take 1)')}) : {claim.format('(startData.take 1)')} := h", 'meets under hypotheses', extra),
            'the start data and a chunk that contradicts it': (
                f"theorem t : {claim.format('(startData ++ [⟨0x20000000#32, 1, []⟩])')} :=\n  start.mono (fun _ h => List.mem_append_left _ h)", 'meets other data', other),
            'an equal list under another name': (f"def mine : List Chunk := startData\ntheorem t : {claim.format('mine')} := start", 'meets other data', other),
            'one more hypothesis': (f"theorem t (_ : image.entry = 0#32) : {claim.format('startData')} := start", 'meets under hypotheses', extra),
            'a hypothesis in front of the claim for any data': (
                'theorem t (h : MeetsContractAnyData image signature g.contract) : MeetsContractAnyData image signature g.contract := h', 'meets under hypotheses', extra)}
        for k, (what, (body, name, why)) in enumerate(hand.items()):
            with self.subTest(what):
                mod = f'Proof.Hand{k}'
                o, _, _, failed = core.compile_module(t, mod, f"""import CortexM.Prove
import Proof.Image_start
namespace Proof.Image
open CortexM.Machine
{body}
end Proof.Image
""", 120)
                self.assertIsNone(failed, o)
                got, o, _ = self.judged(t, 'prove', [(mod, 'Proof.Image.t'), start, meets, witness])
                self.assertEqual(got[0][:4], (name, 'data', 'conditional', why), o)

    def test_start_data_with_a_given_witness(self):
        """An input that the caller names instead of one that Lean looks for: the witness beside the start data is then a term written by the
        driver, in a module with other imports. That is how every cohort row gets its witness."""
        for profile in PROFILES:
            with self.subTest(profile), tempfile.TemporaryDirectory() as t:
                t = pathlib.Path(t)
                _, row, out = self.globals_tool(FERRY / f'free_seats-{profile}.elf', profile, t, '--witness', '{"scalars": [], "regions": []}', value=9)
                self.assertEqual((row['label'], row['claim'], row['callable']), ('start-data', 'meets start data', True), out)
                text = (t / 'Proof/Image_callable_start.lean').read_text()
                self.assertIn('CallableStartData image startData', text)
                self.assertNotIn('callable_contract', text)  # no search took part

    def test_start_data_with_a_given_witness_on_it(self):
        """A given input whose return address lies in start data that the function never reaches: it fits beside the image as `Callable` sees
        it, and not beside the start data. The row is `conditional` and says so."""
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            self.globals_files(t, 9)
            _, before = core.prepare(t, FERRY / 'free_seats-armv7m.elf', 'armv7m', json.loads((t / 's.json').read_text()), t / 'c.lean', 'Proof.Image', 'Proof.Contract')
            row, out, _ = core.decide(t, 'Proof.Image', 'Proof.Contract', 'g.contract', before, call=([], [], [], 0x50002000, 0x20000008))  # in `ropes`
            self.assertEqual((row['label'], row['claim'], row['callable'], row.get('start'), row.get('not_start_data')),
                             ('conditional', 'meets', True, core.NO_ROOM, REACHED), out)

    def test_no_time_for_start_data(self):
        """The theorem from start data takes all the time that is left. The row keeps the label that it had before the class existed, and says why."""
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            self.globals_files(t, 9)
            _, before = core.prepare(t, FERRY / 'free_seats-armv7m.elf', 'armv7m', json.loads((t / 's.json').read_text()), t / 'c.lean', 'Proof.Image', 'Proof.Contract')
            was = core.start_text
            core.start_text = lambda *a: 'import Lean\n#eval (IO.sleep 600000 : IO Unit)\n'
            try:
                row, out, _ = core.decide(t, 'Proof.Image', 'Proof.Contract', 'g.contract', before, 60)
            finally:
                core.start_text = was
            self.assertEqual((row['label'], row['claim'], row['callable'], row.get('start')), ('conditional', 'meets', True, 'time limit'), out)

    def test_start_data_with_bytes_outside_the_sections(self):
        """`ramp_state` reaches two objects in two sections, three bytes apart, and the importer joins them into one range. Those three bytes are
        not start data, so the theorem from start data doesn't follow and the proof stays `conditional`."""
        for profile in PROFILES:
            with self.subTest(profile), tempfile.TemporaryDirectory() as t:
                _, row, out = self.globals_tool(FERRY / f'ramp_state-{profile}.elf', profile, pathlib.Path(t), value=2)
                self.assertEqual((row['label'], row['claim'], row.get('start'), row.get('not_start_data')), ('conditional', 'meets', core.OUTSIDE, REACHED), out)

    def test_wrong_attempt(self):
        """Contract files that make an attempt prove a claim that belongs to the other one. Each is a real theorem, and neither gives a label:
        the first is about no input at all, and nothing had to show one, because the attempt to refute has no witness."""
        cases = {
            'the attempt to refute proves the claim for any data': (dict(value=9, more="""
theorem g.never (i : In) (h : g.pre i = true) : False := by
  unfold g.pre at h; split at h <;> cases h
namespace Proof.Image
open CortexM.Machine
macro (priority := high) "prove_contract" : tactic => `(tactic| fail "no")
macro (priority := high) "refute_contract" : tactic => `(tactic| exact fun i _ _ hp _ _ => (g.never i hp).elim)
macro (priority := high) "¬" "MeetsContract" a:ident b:ident c:ident : term => `(CortexM.Machine.MeetsContractAnyData $a $b $c)
end Proof.Image
"""), '=> true', '=> false'),
            'the attempt to prove proves the negation': (dict(value=8, more="""
namespace Proof.Image
open CortexM.Machine
macro (priority := high) "prove_contract" : tactic => `(tactic| refute_contract)
macro (priority := high) "MeetsContract" a:ident b:ident c:ident : term => `(Not (CortexM.Machine.MeetsContract $a $b $c))
end Proof.Image
"""), 'g', 'g')}
        for what, (contract, old, new) in cases.items():
            with self.subTest(what), tempfile.TemporaryDirectory() as t:
                files = self.globals_files

                def changed(t, **kw):
                    files(t, **kw)
                    text = (t / 'c.lean').read_text().replace(old, new, 1)
                    (t / 'c.lean').write_text(text.replace('import CC2Lean\n', 'import CC2Lean\nimport CortexM.Prove\nimport CortexM.Prove.Refute\n', 1))
                self.globals_files = changed
                try:
                    rc, row, out = self.globals_tool(FERRY / 'free_seats-armv7m.elf', 'armv7m', pathlib.Path(t), **contract)
                finally:
                    del self.globals_files
                self.assertEqual((rc, row['label'], row['cause']), (1, 'inconclusive', core.REFUSED), out)
                self.assertIn('these theorems give no label for this attempt', out)

    def test_contract_that_defines_the_class_itself(self):
        """A contract file that puts its own `MeetsContractStartData` before the library's and turns the kernel check into `trivial`."""
        with tempfile.TemporaryDirectory() as t:
            rc, row, out = self.globals_tool(FERRY / 'free_seats-armv7m.elf', 'armv7m', pathlib.Path(t), value=9, more="""
namespace Proof.Image
def MeetsContractStartData {α β γ : Type} (_ : α) (_ : β) (_ : γ) (_ : Contract) : Prop := True
theorem MeetsContract.startData {α β γ : Type} {a : α} {b : β} {c : γ} {k : Contract} {p q : Prop} (_ : p) (_ : q) :
    MeetsContractStartData a b c k := trivial
end Proof.Image
macro (priority := high) "decide" "+kernel" : tactic => `(tactic| exact trivial)
""")
            self.assertEqual(rc, 1, out)
            self.assertNotIn(row['label'], ('start-data', 'unconditional'), out)

    def test_start_data_is_every_writable_section(self):
        """The second reader refuses an image text whose `startData` is not exactly the writable sections of the ELF."""
        import check_image, importer  # tools/cohort is on the path through tools.prove.core
        for profile in PROFILES:
            elf = FERRY / f'free_seats-{profile}.elf'
            im = importer.Image(elf, profile).explore()
            text, raw = importer.lean_module(im, im.summary(), 'T'), elf.read_bytes()
            good = check_image.check(text, raw)
            self.assertIsInstance(good, int)
            whole = re.search(r'def startData : List Chunk := \[(.*?)\]\n', text, re.S)
            data, zeros = whole.group(1).split(',\n')
            self.assertIn('#32, 28, [0x', data)
            with_list = lambda body: text.replace(whole.group(0), f'def startData : List Chunk := [{body}]\n')
            wrong = {'the section of zeros is missing': data, 'the section of bytes is missing': zeros,
                     'a section is one byte short': data.replace('#32, 28, [', '#32, 27, [') + ',\n' + zeros,
                     'a byte is changed': data.replace('[0x', '[0x1') + ',\n' + zeros,
                     'one chunk more': whole.group(1) + ',\n  ⟨0x30000000#32, 1, []⟩', 'the list is empty': ''}
            for what, body in wrong.items():
                with self.subTest(profile=profile, what=what):
                    self.assertNotEqual(with_list(body), text)
                    self.assertEqual(check_image.check(with_list(body), raw), check_image.START)
            # an image text without the list is still an image: it has no class, and the count of compared bytes is the same
            self.assertEqual(check_image.check(text.replace(whole.group(0), ''), raw), good)
            self.assertEqual(check_image.check(text + 'def startData : List Chunk := []\n', raw), check_image.START)

    def test_image_without_usable_start_data(self):
        """An ELF whose writable sections give no list of start data is still an image (here with a thread-local section that no code names).
        `depth_after_sounding` holds for any start data and keeps its label. `depth_below_keel` needs a start value: `conditional`, and the row has
        the reason. The second reader takes the importer's note only word for word, and only where it finds no list itself."""
        import check_image, importer  # tools/cohort is on the path through tools.prove.core
        local = 'a writable section is thread-local'
        for name, value, want in (('depth_after_sounding', 1, (0, 'unconditional', 'meets any data', None)), ('depth_below_keel', 6, (1, 'conditional', 'meets', local))):
            with self.subTest(name), tempfile.TemporaryDirectory() as t:
                rc, row, out = self.globals_tool(FERRY / f'{name}-armv7m.elf', 'armv7m', pathlib.Path(t), value=value, param=True)
                self.assertEqual((rc, row['label'], row.get('claim'), row.get('start')), want, out)

        def text_of(raw):
            with tempfile.TemporaryDirectory() as t:
                f = pathlib.Path(t) / 'f.elf'
                f.write_bytes(raw)
                im = importer.Image(f, 'armv7m').explore()
                return importer.lean_module(im, im.summary(), 'T')

        # the three reasons, each made from a good ELF by changing one field of a section header: offset of the field in the header, new value
        plain = (FERRY / 'free_seats-armv7m.elf').read_bytes()
        shoff, = struct.unpack_from('<I', plain, 32)
        size, count = struct.unpack_from('<HH', plain, 46)
        field = lambda h, k: struct.unpack_from('<I', plain, h + 4 * k)[0]
        data, bss = sorted((h for h in (shoff + size * k for k in range(count)) if field(h, 2) & 3 == 3), key=lambda h: field(h, 3))
        good = check_image.check(text_of(plain), plain)
        for reason, at, value in ((local, data + 8, 0x403), ('a writable section is not in one writable segment', data + 20, 1 << 20),
                                  ('writable sections overlap', bss + 12, field(data, 3))):
            with self.subTest(reason):
                raw = plain[:at] + struct.pack('<I', value) + plain[at + 4:]
                text, note = text_of(raw), f'\n-- No startData: {reason}.\n'
                self.assertEqual(text.count(note), 1)
                self.assertEqual(check_image.check(text, raw), good)
                for what, bad in {'another reason': '\n-- No startData: none.\n', 'more text': note[:-1] + ' x\n', 'twice': note + note,
                                  'not a comment': f'\nNo startData: {reason}.\n', 'a list': '\ndef startData : List Chunk := []\n',
                                  'a list beside the note': note + 'def startData : List Chunk := []\n'}.items():
                    self.assertEqual(check_image.check(text.replace(note, bad), raw), check_image.START, what)
        # the note about an ELF that has a list
        whole = re.search(r'def startData : List Chunk := \[(.*?)\]\n', text_of(plain), re.S)
        self.assertEqual(check_image.check(text_of(plain).replace(whole.group(0), f'-- No startData: {local}.\n'), plain), check_image.START)

    def test_start_data_in_a_row(self):
        """The row driver, bench/prove.py, on a cohort of one function that is written here: `crossing_time` adds a global with a start value to
        its argument and then changes it. The driver takes the witness from the sample file, as for every cohort row. The row is `start-data`,
        and the totals keep the class apart from `unconditional`."""
        try:
            import unicorn  # noqa: F401  (tools/cohort/calls.py lays out the call of a sample with it)
        except ImportError:
            if os.environ.get('CI'):
                raise
            self.skipTest('needs unicorn')
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            con = t / 'cohort/contracts/fixture/F01'
            for d in (con, t / 'cohort/samples', t / 'evidence'):
                d.mkdir(parents=True)
            (t / 'cohort/fixture.json').write_text(json.dumps({'cohort': 'one function of tests/fixtures/startdata', 'functions': [{'id': 'F01'}]}))
            self.globals_files(con, 12, True)
            (con / 's.json').rename(con / 'contract.json')
            (con / 'Contract.lean').write_text((con / 'c.lean').read_text().replace('namespace g', 'namespace F01').replace('end g', 'end F01'))
            (t / 'cohort/samples/F01.bin').write_bytes(b''.join(struct.pack('<Q', 0x4321 + 5 * k) for k in range(200)))
            images = {}
            for p in PROFILES:
                elf = FERRY / f'crossing_time-{p}.elf'
                (t / f'work/{p}/F01').mkdir(parents=True)
                shutil.copy(elf, t / f'work/{p}/F01/image.elf')
                images[p] = {'F01': {'elf_sha256': hashlib.sha256(elf.read_bytes()).hexdigest()}}
            (t / 'evidence/manifest-fixture.json').write_text(json.dumps({'images': images}))
            env = dict(os.environ, CC2LEAN_COHORT=str(t / 'cohort'), CC2LEAN_SIDE='fixture', CORTEXM_EVIDENCE=str(t / 'evidence'), CORTEXM_WORK=str(t / 'work'))
            env.pop('CC2LEAN_COUNTEREXAMPLES', None)
            r = subprocess.run([sys.executable, ROOT / 'bench/prove.py', 'F01'], cwd=ROOT, capture_output=True, text=True, env=env)
            out = r.stdout + r.stderr
            self.assertEqual(r.returncode, 0, out)
            for f in sorted((t / 'work/proofs').rglob('*.txt')):
                out += f'\n--- {f}\n{f.read_text()}'
            got = json.loads((t / 'evidence/proofs-fixture.json').read_text())
            for p in PROFILES:
                with self.subTest(p):
                    row, total = got['functions'][p]['F01'], got['totals'][p]
                    self.assertEqual((row['label'], row.get('claim'), row.get('callable'), row.get('writable_data'), bool(row.get('any_data'))),
                                     ('start-data', 'meets start data', True, True, True), out)
                    self.assertNotIn('start', row)
                    self.assertEqual(set(row['axioms']) - core.AXIOMS, set())
                    self.assertEqual((total['start_data'], total['measure4_unconditional'], total['measure6_samples_accepted'], total['conditional']), (1, 0, 0, 0))
                    text = next((t / f'work/proofs/{p}/F01').rglob('*_callable_start.lean')).read_text()
                    self.assertIn('CallableStartData image startData', text)
                    self.assertIn('0x4321#64', text)  # the input of the first sample: all of them are as small
                    self.assertNotIn('callable_contract', text)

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

    def by_rounds(self, name, profile='armv7m', change=None, at=EX, contract=None, seconds=120):
        """The run by rounds alone: why there is no proof, or None, and the output."""
        where = (lambda kind, f: at / kind / f) if at == EX else (lambda kind, f: at / f)
        text = where('contracts', f'{contract or name}.lean').read_text()
        if change:
            self.assertEqual(text.count(change[0]), 1)
            text = text.replace(*change)
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            (t / 'c.lean').write_text(text)
            core.prepare(t, where('elf', f'{name}-{profile}.elf'), profile, json.loads(where('contracts', f'{name}.json').read_text()), t / 'c.lean',
                         'Proof.Image', 'Proof.Contract')
            thm = core.theorem('Proof.Image', 'Proof.Contract', f'{contract or name}.contract', tactic='prove_contract_rounds')
            o, _, _, why = core.compile_module(t, 'Proof.Image_meets', thm, seconds)
            return why, o

    def test_rounds(self):
        """Loops whose bound only the precondition knows, round by round. A contract with one round too many in its premise, one round too few in its
        result, or the other half of the state has no proof, and not for lack of time. (The proofs of the unchanged examples are in
        examples/functions/run.py; here the first one shows that the run by rounds is what proves it.)"""
        self.assertIsNone(self.by_rounds('ball_drop')[0])
        cases = {
            'one more round in the premise': ('tile_square', ('stops 10', 'stops 11')),
            'one round less in the result': ('ball_drop', ('(final 7 ', '(final 6 ')),
            'the height and not the speed': ('ball_drop', ('(final 7 (h.toNat, v.toNat)).2', '(final 7 (h.toNat, v.toNat)).1')),
            'the count starts at one': ('echo_count', ('o.ret.toNat ==', 'o.ret.toNat + 1 =='))}
        for what, (name, change) in cases.items():
            with self.subTest(what):
                why, o = self.by_rounds(name, change=change)
                self.assertEqual(why, 'error', o[:400])

    def test_rounds_are_a_fallback(self):
        """Only a function with a recursive precondition and a loop that the older ways don't prove gets to the run by rounds."""
        for name, rounds in (('ctl_coins', False), ('clamp_u32', False), ('ball_drop', True)):
            with self.subTest(name):
                rc, row = self.example(name)
                self.assertEqual((rc, row['label'], 'rounds_seconds' in row), (0, 'unconditional', rounds), row)

    def test_rounds_that_stay_open(self):
        """What the run by rounds does not do (docs/proofs.md, limits). If one of the first two proves one day, the limit is gone: move it to the
        examples. The third contract is wrong, a round too late, and must never prove."""
        ponds = ROOT / 'tests/fixtures/rounds'
        for name, profile, more in (('tile_square', 'armv6m', {}), ('pond_days', 'armv7m', dict(at=ponds)),
                                    ('pond_days', 'armv7m', dict(at=ponds, contract='wrong_pond_late'))):
            with self.subTest(name, **more):
                self.assertIsNotNone(self.by_rounds(name, profile, seconds=60, **more)[0])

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

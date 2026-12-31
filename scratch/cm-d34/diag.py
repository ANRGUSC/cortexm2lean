"""Diagnosis of one cohort function on a hosted runner (agent cm-d34). NOT FOR MERGING.

    python3 scratch/cm-d34/diag.py ID SECONDS CLAIM...      (PROFILE before ID) CLAIM is MeetsContractAnyData or MeetsContract

Runs the tool's own proof step for each claim with the step log switched on and prints ONLY numbers and general causes:
times, counts of paths, kinds of loop decisions and kinds of open goals (which library functions occur in them, never a term,
a name of the function's own definitions, a contract text, an input or an address). Never scorecard evidence."""
import collections, os, pathlib, re, sys, tempfile, threading, time

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / 'tools/cohort')]
from tools.prove import core  # noqa: E402
from common import contract, contract_dir  # noqa: E402

OUT = pathlib.Path(os.environ.get('ADHOC_OUT', tempfile.mkdtemp()))
RECORD = re.compile(r'^(\d+ (pc|value|omega\?) |tt: |omega \d+ ms|post goal|open: |split on|loop \d+: |plan \d+ |with(out)? loop summaries|'
                    r'steps \d+ splits|path end|kernel \d+|\d+ the other run|\d+ filled|\d+ condition|\d+ path|bounds|fnf|call |summary due|retry |admitted: |finish \d+ ms)')
# words of Lean's library and of the prover that may be named in a general cause
VOCAB = ('List.getD getD List.length length List.replicate replicate List.take take List.drop drop List.map map List.range range dropLast '
         'idxOf BitVec.setWidth setWidth BitVec.toNat toNat BitVec.ofNat ofNat BitVec.extractLsb extractLsb BitVec.signExtend signExtend '
         'ite fill gen Mm.get Mm.wr Mm.base mout splice slice bytes flat Byte Word True False').split()


def says(*a):
    line = ' '.join(str(x) for x in a)
    print(line, flush=True)
    with open(OUT / 'diag.txt', 'a') as f:
        f.write(line + '\n')


def literal_list(text):
    """Explicit lists `[a, b, ..]` followed by `.getD`: (number of elements, all equal, index is a numeral, default equals the elements)."""
    out = []
    for m in re.finditer(r'\[([^\[\]]*)\]\.getD\s+(\([^()]*(?:\([^()]*\)[^()]*)*\)|\S+)\s+(\S+)', text):
        el = [e.strip() for e in m.group(1).split(',')] if m.group(1).strip() else []
        dflt = m.group(3).rstrip(')')
        norm = lambda s: re.sub(r'^(\d+)$', r'\1#8', s)
        out.append((len(el), len(set(el)) <= 1, bool(re.fullmatch(r'\d+', m.group(2))), all(norm(e) == norm(dflt) for e in el)))
    return out


def kind(goal):
    """A general description of the conclusion of an open goal."""
    concl = goal.split('⊢', 1)[1] if '⊢' in goal else goal
    hyps = goal.split('⊢', 1)[0]
    flat = ' '.join(concl.split())
    words = collections.Counter(w for w in re.findall(r"[A-Za-z_][A-Za-z0-9_.']*", flat) if w in VOCAB or w.split('.')[-1] in VOCAB)
    rel = ('not ' if flat.startswith('¬') else '') + ('and ' if '∧' in flat else '') + ('or ' if '∨' in flat else '') + (
        'forall ' if '∀' in flat else '') + ('if ' if ' if ' in f' {flat} ' else '') + (
        'equation' if '=' in flat.replace('≤', '').replace('≥', '') else 'order' if re.search('[≤<]', flat) else 'other')
    lits = literal_list(flat)
    widths = sorted(set(re.findall(r'setWidth (\d+)', flat)))
    parts = [rel, 'size ' + str(len(flat) // 50 * 50) + '+', 'words ' + ','.join(f'{w.split(".")[-1]}:{n}' for w, n in sorted(words.items()))]
    if lits:
        parts.append('explicit lists read ' + ';'.join(f'{n} elements, all equal {"yes" if eq else "no"}, index a number {"yes" if num else "no"}, '
                                                        f'equal to the default {"yes" if d else "no"}' for n, eq, num, d in lits))
    if widths:
        parts.append('narrowed to widths ' + ','.join(widths))
    parts.append('index hypothesis ' + ('yes' if re.search(r'^h?j\s*:', hyps, re.M) else 'no'))
    parts.append('loop index left ' + ('yes' if re.search(r'^i\s*:', hyps, re.M) else 'no'))
    return ' | '.join(parts)


def general(msg):
    """The general part of a message of the prover."""
    for pat, text in ((r'a loop with a summary', 'a loop with a summary is due'), (r'not solved', 'contract goal not solved'),
                      (r'bound not proved', 'memory bound not proved'), (r'unknown distance', 'store at an unknown distance'),
                      (r'step limit|repeats', 'step limit'), (r'outside the segments', 'access that could not be placed'),
                      (r'open goals', 'open goals'), (r'length', 'a length'), (r'offsets', 'offsets'), (r'contents after an iteration', 'contents after an iteration'),
                      (r'not shown for the next iteration', 'not shown for the next iteration'), (r'not equal', 'registers not equal at the head')):
        if re.search(pat, msg):
            return text
    # the fixed beginning of a message in the prover's own source
    best = ''
    for f in (ROOT / 'CortexM/Prove').glob('*.lean'):
        for m in re.finditer(r'(?:throwError|throw <\| \.userError|m!|s!)\s*(?:m!|s!)?"([^"{]{4,})', f.read_text()):
            if m.group(1) in msg and len(m.group(1)) > len(best):
                best = m.group(1)
    if best:
        return 'source message: ' + best
    for pat in ('deterministic', 'maximum recursion', 'deep recursion', 'application type mismatch', 'type mismatch', 'unknown constant', 'interrupted',
                'kernel', 'failed to synthesize', 'No goals', 'unsolved goals', 'motive', 'simp', 'rewrite', 'omega', 'rfl', 'declaration'):
        if pat in msg:
            return 'message of Lean about: ' + pat
    return 'another message'


def read_log(path):
    recs, cur = [], None
    if not path.exists():
        return recs
    for line in path.read_text(errors='replace').split('\n'):
        if RECORD.match(line):
            cur = [line]
            recs.append(cur)
        elif cur is not None:
            cur.append(line)
    return recs


def report(claim, recs):
    t0 = t = None
    heads, ends, opens, steps, admitted, fin, om = {}, [], [], 0, [], [], []
    loops, plans, restarts, splits = collections.Counter(), [], [], 0
    name = lambda h: heads.setdefault(h, f'loop {len(heads) + 1}')
    for r in recs:
        head = r[0]
        m = re.match(r'^(\d+) pc (\d+) steps (\d+)', head)
        if m:
            t = int(m.group(1))
            t0 = t if t0 is None else t0
            steps += 1
            continue
        now = None if t is None else round((t - t0) / 1000, 1)
        if head.startswith('post goal'):
            ends.append(now)
        elif head.startswith('open: '):
            opens.append((now, kind('\n'.join(r))))
        elif (m := re.match(r'^finish (\d+) ms', head)):
            fin.append(int(m.group(1)))
        elif head.startswith('admitted: '):
            admitted.append((now, ('step: ' if head.startswith('admitted: step') else '') + general(' '.join(r)[:600])))
        elif (m := re.match(r'^omega (\d+) ms', head)):
            om.append(int(m.group(1)))
        elif head.startswith('split on'):
            splits += 1
        elif (m := re.match(r'^loop (\d+): (.*)', head)):
            what = m.group(2)
            if what.startswith('no summary: '):
                what = 'no summary: ' + what[12:].split(':')[0][:60]
            elif what.startswith('steps '):
                what = f'plan with {" ".join(r).count("fun i")} bounds'
            else:
                what = what.split(':')[0][:40]
            loops[(name(m.group(1)), what)] += 1
        elif (m := re.match(r'^plan (\d+) \d+ (\d+) ms', head)):
            plans.append((name(m.group(1)), int(m.group(2))))
        elif (m := re.match(r'^(with(out)? loop summaries), since: (.*)', head)):
            restarts.append((now, m.group(1), general(' '.join(r)[:400])))
    says(f'  last step logged at {None if t is None else round((t - t0) / 1000, 1)} s; kinds of records in the last 40: ' + ', '.join(f'{n} {k}' for k, n in
         collections.Counter(re.sub(r'[0-9]+', 'N', ' '.join(r[0].split()[:2])) if re.match(r'[0-9a-z ]+$', ' '.join(r[0].split()[:2])) else 'other' for r in recs[-40:]).items()))
    says(f'  {claim}: steps logged {steps}, path ends (contract goals) {len(ends)}, splits logged {splits}')
    if ends:
        says(f'  path ends at seconds: first {ends[0]}, last {ends[-1]}; by 30 s: ' +
             ' '.join(str(sum(1 for e in ends if e is not None and lo <= e < lo + 30)) for lo in range(0, 300, 30)))
    for (h, what), n in sorted(loops.items()):
        says(f'  {h}: {what}: {n} times')
    if plans:
        by = collections.defaultdict(list)
        for h, ms in plans:
            by[h].append(ms)
        for h, v in sorted(by.items()):
            says(f'  {h}: {len(v)} trial plans, {sum(v) / 1000:.1f} s together, longest {max(v) / 1000:.1f} s')
    for now, what, why in restarts:
        says(f'  restart at {now} s: {what}, since: {why}')
    if om:
        says(f'  slow linear arithmetic calls logged: {len(om)}, {sum(om) / 1000:.1f} s together, longest {max(om) / 1000:.1f} s')
    if fin:
        says(f'  contract goals closed: {len(fin)}, {sum(fin) / 1000:.1f} s together, longest {max(fin) / 1000:.1f} s, median {sorted(fin)[len(fin) // 2] / 1000:.1f} s')
    for k, n in collections.Counter(k for _, k in admitted).most_common():
        says(f'  admitted (experiment): {n} x {k}, at seconds ' + ' '.join(str(t) for t, kk in admitted if kk == k)[:300])
    kinds = collections.Counter(k for _, k in opens)
    says(f'  open goals logged: {len(opens)}, kinds: {len(kinds)}')
    for k, n in kinds.most_common(12):
        first = min(t for t, kk in opens if kk == k and t is not None) if any(t is not None for t, kk in opens if kk == k) else None
        says(f'    {n} x (first at {first} s): {k}')


def main():
    prof, fid, secs, claims = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4:]
    base = pathlib.Path(os.environ.get('ADHOC_IMAGES', '/home/claude/work/cortexm'))
    elf = next(p for p in (base / prof / fid / 'image.elf', base / 'cortexm' / prof / fid / 'image.elf', base / fid / 'image.elf') if p.exists())
    os.environ['CMSTAT'] = '1'
    for k in [c for c in claims if '=' in c]:  # switches of the experiment branch, as NAME=1
        os.environ[k.split('=')[0]] = k.split('=')[1]
        claims.remove(k)
    out = pathlib.Path(tempfile.mkdtemp(prefix='diag'))
    mod, con = f'Cohort.{prof.capitalize()}.{fid}', f'Cohort.Contracts.{prof}_{fid}'
    try:
        core.prepare(out, elf, prof, contract(fid), contract_dir(fid) / 'Contract.lean', mod, con)
    except core.Unprepared as e:
        says(fid, 'unprepared:', e.cause)
        return 1
    tactic = os.environ.get('TACTIC', 'prove_contract')
    for claim in claims:
        log = out / f'{claim}.steps'
        os.environ['CMLOG'] = str(log)
        seen, stop = [], threading.Event()

        def watch():
            t0 = time.time()
            while not stop.wait(1):
                mb = 0
                for d in os.listdir('/proc'):
                    if d.isdigit():
                        try:
                            if pathlib.Path('/proc', d, 'comm').read_text().strip() == 'lean':
                                mb += core.resident(int(d)) // 1024
                        except OSError:
                            pass
                seen.append((round(time.time() - t0), mb))
        w = threading.Thread(target=watch)
        w.start()
        o, s, peak, why = core.compile_module(out, f'{mod}_{claim}', core.theorem(mod, con, f'{fid}.contract', 'meets', claim, tactic), secs)
        stop.set(); w.join()
        says('  memory of lean in MB every 10 s: ' + ' '.join(str(mb) for t, mb in seen if t % 10 == 0))
        m = re.search(r'loops: (\d+) summaries, (\d+) trial runs, at most (\d+) open', o)
        says(f'{fid} {claim}: {"proved (not judged)" if why is None else why + " / " + core.cause(o)}, {s} s, {peak} MB' +
             (f', loops message: {m.group(1)} summaries, {m.group(2)} trial runs, {m.group(3)} open conditions' if m else ''))
        st = re.search(r'steps (\d+) splits (\d+) omega (\d+) ms (\d+)', o)
        if st:
            says(f'  run tactic: steps {st.group(1)}, splits {st.group(2)}, omega calls {st.group(3)}, {int(st.group(4)) / 1000:.1f} s inside the run, {s - int(st.group(4)) / 1000:.1f} s outside')
        says(f'  error lines {len(re.findall(r"error:", o))}, general cause of the first: {general(o[o.find("error:"):][:3000]) if "error:" in o else "none"}')
        report(claim, read_log(log))
    return 0


if __name__ == '__main__':
    sys.exit(main())

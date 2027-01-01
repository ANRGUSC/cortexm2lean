#!/usr/bin/env python3
"""Measures 4 (contracts proved) and 6 (sampled inputs a proved theorem accepts) on one side of the cohort.

    CC2LEAN_COHORT=... CORTEXM_WORK=<folder of a finished bench/run.py> python3 bench/prove.py [--new] [ID or PROFILE/ID ...]

With arguments only these functions are measured again, the other rows stay as they are. --new skips a row that was measured with
the same ELF, signature, contract, prover, runner and limits, so it also resumes a run that was stopped. Rows are written as they finish, to
evidence/proofs-<side>.json. They hold ids, numbers, hashes and general causes. Lean's messages and all generated files stay in
CORTEXM_WORK/proofs. CC2LEAN_SIDE names another side of the cohort than `dev`, and CORTEXM_EVIDENCE another folder.

Needs the ELFs that bench/run.py built, nothing else of it. Builds the prover first. Two functions run at a time (PROVE_PARALLEL=1: one),
each with 2 cores, 6 GB and 5 minutes for proof, witness and search for a counterexample. `check_seconds` is the time of the separate judge,
which checks the finished theorem a second time and isn't part of the 5 minutes."""
import collections, concurrent.futures as cf, json, os, pathlib, subprocess as sp, sys, traceback
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tools/cohort')]
from tools.prove.core import AXIOMS, LIMIT_MB, LIMIT_S, CORES, Unprepared, decide, prepare, versions  # noqa: E402
from common import PROFILES, contract, contract_dir, evidence, functions, listing, manifest, samples, sha, side, work  # noqa: E402

EVID = evidence() / f'proofs-{side()}.json'
SECONDS = min(LIMIT_S, int(os.environ.get('PROVE_SECONDS', LIMIT_S)))  # a quick run may use less than the limit, never more


def inputs(profile, fid):
    """What a row depends on besides prover and runner."""
    d, h = contract_dir(fid), lambda f: sha(f) if f.exists() else None
    return {'elf_sha256': h(work() / profile / fid / 'image.elf'), 'contract_sha256': h(d / 'Contract.lean'), 'signature_sha256': h(d / 'contract.json'),
            'limits': {'seconds': SECONDS, 'memory_mb': LIMIT_MB}}


def one(job):
    """One row. Whatever goes wrong with this function is its own cause, and only the general part of it is public."""
    profile, fid = job
    out = work() / 'proofs' / profile / fid
    out.mkdir(parents=True, exist_ok=True)
    fail = lambda label, why: {'label': label, 'cause': why, 'seconds': 0, 'peak_mb': 0}
    try:
        row = measure(profile, fid, out)
    except Unprepared as e:
        row = fail('unsupported', e.cause)
        (out / 'error.txt').write_text(str(e))
    except Exception as e:
        row = fail('inconclusive', f'the runner failed ({type(e).__name__})')
        (out / 'error.txt').write_text(traceback.format_exc())
    return row


def measure(profile, fid, out):
    import calls
    mod, con, elf = f'Cohort.{profile.capitalize()}.{fid}', f'Cohort.Contracts.{profile}_{fid}', work() / profile / fid / 'image.elf'
    built = json.loads(manifest().read_text())['images'][profile].get(fid, {}).get('elf_sha256')
    if not elf.exists() or not built:
        raise Unprepared('not built')
    if sha(elf) != built:
        raise Unprepared('this build is not the one of the manifest')
    checked, before = prepare(out, elf, profile, contract(fid), contract_dir(fid) / 'Contract.lean', mod, con)
    path = os.environ.get('CC2LEAN_COUNTEREXAMPLES')  # inputs given by hand, not public like the contracts
    given = json.loads(pathlib.Path(path).read_text()).get(fid) if path else None
    ps = contract(fid)['params']
    c = min((calls.Call(fid, k, ps, x) for k, x in enumerate(samples(fid, ps))), key=lambda c: sum(map(len, c.regions)))
    data = '  data := []\n' not in (out / (mod.replace('.', '/') + '.lean')).read_text()
    row, log, _ = decide(out, mod, con, f'{fid}.contract', before, SECONDS, (c.scalars, c.regions, c.addr, c.sp, calls.RET),
                         given and f"{given['scalars']} {given['regions']}", data)
    (out / 'messages.txt').write_text(log)
    return dict(row, bytes_checked=checked, writable_data=data)


def write(res):
    # scorecard v1.1: `start_data` is a class of its own beside `measure4_unconditional`. The two are never added up here.
    total, n = {}, len(functions())
    for p, rs in res.items():
        c = collections.Counter(r['label'] for r in rs.values())
        total[p] = {'functions': n, 'measured': len(rs), 'measure4_unconditional': c['unconditional'], 'start_data': c['start-data'], 'contradicted': c['contradicted'], 'labels': dict(c), 'conditional': c['conditional'],
                    'measure6_samples_accepted': 200 * c['unconditional'], 'samples': 200 * n,
                    'causes': dict(collections.Counter(r['cause'] for r in rs.values() if 'cause' in r).most_common())}
    text = json.dumps({'cohort': listing()['cohort'], 'side': side(), 'manifest_sha256': sha(manifest()),
        'limits': {'seconds': LIMIT_S, 'memory_mb': LIMIT_MB, 'cores': CORES, 'parallel': 2}, 'axioms_allowed': sorted(AXIOMS),
        'totals': total, 'functions': res}, indent=1, sort_keys=True) + '\n'
    new = EVID.with_suffix('.tmp')
    new.write_text(text)
    new.replace(EVID)
    return total


def main():
    new = '--new' in sys.argv
    ids = [a for a in sys.argv[1:] if a != '--new']
    known = [(p, f['id']) for p in PROFILES for f in functions()]
    old = json.loads(EVID.read_text())['functions'] if (ids or new) and EVID.exists() else {}
    res = {p: dict(old.get(p, {})) for p in PROFILES}
    sp.run(['lake', 'build', 'CortexM.Prove', 'CC2Lean', 'checkproof'], cwd=ROOT, check=True, stdout=sp.DEVNULL)
    now = versions()
    commits = {k: v for k, v in now.items() if k.endswith('commit')}
    now = {k: v for k, v in now.items() if k not in commits}
    want = {j: dict(inputs(*j), **now) for j in known if not ids or j[1] in ids or '/'.join(j) in ids}
    jobs = [j for j, w in want.items() if not (new and w.items() <= res[j[0]].get(j[1], {}).items())]
    print(f'{len(jobs)} rows to measure, {len(want) - len(jobs)} kept, {commits}', flush=True)
    with cf.ThreadPoolExecutor(int(os.environ.get('PROVE_PARALLEL', 2))) as ex:  # the work is in processes of its own
        todo = {ex.submit(one, j): j for j in jobs}
        try:
            for x in cf.as_completed(todo):
                (p, f), row = todo[x], x.result()
                res[p][f] = dict(row, **commits, **want[p, f])
                print(p, f, row['label'], row.get('cause', ''), f"{row['seconds']} s {row['peak_mb']} MB, check {row.get('check_seconds', 0)} s", flush=True)
                write(res)
        except BaseException:  # the library changed, or Ctrl-C: nothing new starts
            ex.shutdown(cancel_futures=True)
            raise
    for p, t in write(res).items():
        print(p, json.dumps(t))


if __name__ == '__main__':
    main()

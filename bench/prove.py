#!/usr/bin/env python3
"""Measures 4 (contracts proved) and 6 (sampled inputs a proved theorem accepts) on one side of the cohort.

    CC2LEAN_COHORT=... CORTEXM_WORK=<folder of a finished bench/run.py> python3 bench/prove.py [--new] [ID or PROFILE/ID ...]

With arguments only these functions are measured again, the other rows stay as they are. --new skips a row that was measured with
the same ELF, contract, prover and limits, so it also resumes a run that was stopped. Rows are written as they finish, to
evidence/proofs-<side>.json. CC2LEAN_SIDE names another side of the cohort than `dev`, and CORTEXM_EVIDENCE another folder.

Needs the images and contracts that bench/run.py compiled. Two functions run at a time, each with 2 cores, 6 GB and 5 minutes."""
import collections, concurrent.futures as cf, json, os, pathlib, sys
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tools/cohort')]
from tools.prove.core import AXIOMS, LIMIT_MB, LIMIT_S, CORES, check_bytes, decide, prover  # noqa: E402
from common import PROFILES, contract, contract_dir, evidence, functions, listing, manifest, samples, sha, side, work  # noqa: E402

GEN = work() / 'lean'
EVID = evidence() / f'proofs-{side()}.json'
SECONDS = min(LIMIT_S, int(os.environ.get('PROVE_SECONDS', LIMIT_S)))  # a quick run may use less than the limit, never more


def inputs(profile, fid):
    """What a row depends on besides the prover."""
    elf, con = work() / profile / fid / 'image.elf', contract_dir(fid) / 'Contract.lean'
    return {'elf_sha256': sha(elf) if elf.exists() else None, 'contract_sha256': sha(con), 'limits': {'seconds': SECONDS, 'memory_mb': LIMIT_MB}}


def one(job):
    import calls
    profile, fid = job
    mod, con = f'Cohort.{profile.capitalize()}.{fid}', f'Cohort.Contracts.{profile}_{fid}'
    src, fail = GEN / (mod.replace('.', '/') + '.lean'), lambda why: (profile, fid, {'label': 'unsupported', 'cause': why, 'seconds': 0, 'peak_mb': 0})
    if not src.with_suffix('.olean').exists() or not (GEN / (con.replace('.', '/') + '.olean')).exists():
        return fail('not imported')
    if (GEN / (con.replace('.', '/') + '.lean')).read_bytes() != (contract_dir(fid) / 'Contract.lean').read_bytes():
        return fail('the compiled contract is another one')
    checked = check_bytes(src.read_text(), (work() / profile / fid / 'image.elf').read_bytes())
    if isinstance(checked, str):
        return fail(f'image check: {checked}')
    path = os.environ.get('CC2LEAN_COUNTEREXAMPLES')  # inputs given by hand, not public like the contracts
    given = json.loads(pathlib.Path(path).read_text()).get(fid) if path else None
    ps = contract(fid)['params']
    c = min((calls.Call(fid, k, ps, x) for k, x in enumerate(samples(fid, ps))), key=lambda c: sum(map(len, c.regions)))
    row, out, f = decide(work() / 'proofs', mod, con, f'{fid}.contract', [os.environ.get('PROVE_LIB', ROOT / '.lake/build/lib/lean'), GEN], SECONDS,
                         (c.scalars, c.regions, c.addr, c.sp, calls.RET), given and f"{given['scalars']} {given['regions']}")
    if f:
        f.with_suffix('.out').write_text(out)
    return profile, fid, dict(row, bytes_checked=checked)


def write(res):
    total, n = {}, len(functions())
    for p, rs in res.items():
        c = collections.Counter(r['label'] for r in rs.values())
        total[p] = {'functions': n, 'measured': len(rs), 'measure4_unconditional': c['unconditional'], 'contradicted': c['contradicted'], 'labels': dict(c),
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
    hashed, commit = prover()
    want = {j: dict(inputs(*j), prover_sha256=hashed) for j in known if not ids or j[1] in ids or '/'.join(j) in ids}
    jobs = [j for j, w in want.items() if not (new and w.items() <= res[j[0]].get(j[1], {}).items())]
    print(f'{len(jobs)} rows to measure, {len(want) - len(jobs)} kept, prover {commit}', flush=True)
    with cf.ProcessPoolExecutor(2, max_tasks_per_child=1) as ex:
        for x in cf.as_completed([ex.submit(one, j) for j in jobs]):
            p, f, row = x.result()
            res[p][f] = dict(row, tool_commit=commit, **want[p, f])
            print(p, f, row['label'], row.get('cause', ''), f"{row['seconds']} s {row['peak_mb']} MB", flush=True)
            write(res)
    for p, t in write(res).items():
        print(p, json.dumps(t))


if __name__ == '__main__':
    main()

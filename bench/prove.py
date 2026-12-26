#!/usr/bin/env python3
"""Measures 4 (contracts proved) and 6 (sampled inputs a proved theorem accepts) on the development cohort.

    CC2LEAN_COHORT=... CORTEXM_WORK=<folder of a finished bench/run.py> python3 bench/prove.py [ID or PROFILE/ID ...]

With arguments only these functions are measured again, the other rows stay as they are. Each row has its own time limit.

Needs the images and contracts that bench/run.py compiled. Two functions run at a time, each with 2 cores, 6 GB and 5 minutes."""
import collections, concurrent.futures as cf, json, os, pathlib, sys
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tools/cohort')]
from tools.prove.core import AXIOMS, LIMIT_MB, LIMIT_S, CORES, prove  # noqa: E402
from common import BENCH, PROFILES, functions, sha, work  # noqa: E402

GEN = work() / 'lean'
EVID = ROOT / 'evidence/proofs-dev.json'
SECONDS = min(LIMIT_S, int(os.environ.get('PROVE_SECONDS', LIMIT_S)))  # a quick run may use less than the limit, never more


def one(job):
    profile, fid = job
    mod = f'Cohort.{profile.capitalize()}.{fid}'
    args = work() / 'proofs', mod, f'Cohort.Contracts.{profile}_{fid}', f'{fid}.contract', [os.environ.get('PROVE_LIB', ROOT / '.lake/build/lib/lean'), GEN]
    path = os.environ.get('CC2LEAN_COUNTEREXAMPLES')  # inputs given by hand, not public like the contracts
    given = json.loads(pathlib.Path(path).read_text()).get(fid) if path else None
    if given:  # the negation is the claim to check
        row, out, f = prove(*args, LIMIT_S, refute=f"{given['scalars']} {given['regions']}")
        row['input'] = 'given'
    else:
        row, out, f = prove(*args, SECONDS)
        if row['label'] == 'inconclusive':
            row2, out2, f2 = prove(*args, 30, refute='')
            if row2['label'] == 'contradicted':
                row, out, f = dict(row2, input='found'), out2, f2
    row['limit_s'] = LIMIT_S if given else SECONDS
    f.with_suffix('.out').write_text(out)
    return profile, fid, row


def main():
    ids = sys.argv[1:]
    jobs = [(p, f['id']) for p in PROFILES for f in functions() if not ids or f['id'] in ids or f"{p}/{f['id']}" in ids]
    old = json.loads(EVID.read_text())['functions'] if ids and EVID.exists() else {}
    res = {p: dict(old.get(p, {})) for p in PROFILES}
    with cf.ProcessPoolExecutor(2, max_tasks_per_child=1) as ex:
        for p, f, row in ex.map(one, jobs):
            res[p][f] = row
            print(p, f, row['label'], row.get('cause', ''), f"{row['seconds']} s {row['peak_mb']} MB", flush=True)
    total = {}
    for p, rs in res.items():
        n = collections.Counter(r['label'] for r in rs.values())
        total[p] = {'functions': len(functions()), 'measure4_unconditional': n['unconditional'], 'contradicted': n['contradicted'], 'labels': dict(n),
                    'measure6_samples_accepted': 200 * n['unconditional'], 'samples': 200 * len(functions()),
                    'causes': dict(collections.Counter(r['cause'] for r in rs.values() if 'cause' in r).most_common())}
        print(p, json.dumps(total[p]))
    EVID.write_text(json.dumps({'cohort': 'cc2lean-shared-v1', 'side': 'dev', 'manifest_sha256': sha(BENCH / 'manifest.json'),
        'limits': {'seconds': LIMIT_S, 'memory_mb': LIMIT_MB, 'cores': CORES, 'parallel': 2}, 'axioms_allowed': sorted(AXIOMS),
        'totals': total, 'functions': res}, indent=1, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()

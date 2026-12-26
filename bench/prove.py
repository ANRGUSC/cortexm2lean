#!/usr/bin/env python3
"""Measures 4 (contracts proved) and 6 (sampled inputs a proved theorem accepts) on the development cohort.

    CC2LEAN_COHORT=... CORTEXM_WORK=<folder of a finished bench/run.py> python3 bench/prove.py [ID ...]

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
    row, out, f = prove(work() / 'proofs', mod, None, f'Cohort.Contracts.{profile}_{fid}', f'{fid}.contract',
                        [os.environ.get('PROVE_LIB', ROOT / '.lake/build/lib/lean'), GEN], SECONDS)
    f.with_suffix('.out').write_text(out)
    return profile, fid, row


def main():
    ids = sys.argv[1:]
    want = [f['id'] for f in functions() if not ids or f['id'] in ids]
    old = json.loads(EVID.read_text())['functions'] if ids and EVID.exists() else {}
    res = {p: dict(old.get(p, {})) for p in PROFILES}
    with cf.ProcessPoolExecutor(2, max_tasks_per_child=1) as ex:
        for p, f, row in ex.map(one, [(p, f) for p in PROFILES for f in want]):
            res[p][f] = row
            print(p, f, row['label'], row.get('cause', ''), f"{row['seconds']} s {row['peak_mb']} MB", flush=True)
    total = {}
    for p, rs in res.items():
        n = collections.Counter(r['label'] for r in rs.values())
        total[p] = {'functions': len(functions()), 'measure4_unconditional': n['unconditional'], 'labels': dict(n),
                    'measure6_samples_accepted': 200 * n['unconditional'], 'samples': 200 * len(functions()),
                    'causes': dict(collections.Counter(r['cause'] for r in rs.values() if 'cause' in r).most_common())}
        print(p, json.dumps(total[p]))
    EVID.write_text(json.dumps({'cohort': 'cc2lean-shared-v1', 'side': 'dev', 'manifest_sha256': sha(BENCH / 'manifest.json'),
        'limits': {'seconds': SECONDS, 'memory_mb': LIMIT_MB, 'cores': CORES, 'parallel': 2}, 'axioms_allowed': sorted(AXIOMS),
        'totals': total, 'functions': res}, indent=1, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()

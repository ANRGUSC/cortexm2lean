#!/usr/bin/env python3
"""Measures 2 (exact-byte import) and 3 (reference agreement) on one side of the cohort, the development side unless CC2LEAN_SIDE names another.

    CC2LEAN_COHORT=.../cohort/dev-v1 CC2LEAN_SRC=.../src python3 bench/run.py [ID ...]

Builds the images if they are missing or differ from the manifest, imports each one, compares the Lean bytes
with the ELF again, compiles the module and runs the 200 frozen inputs in Unicorn and in the Lean model."""
import collections, concurrent.futures as cf, json, os, re, resource, shutil, subprocess as sp, sys, time, traceback
import calls, check_image
from common import *
from importer import Image, Refused, lean_module

LIMIT_S, LIMIT_KB = 300, 6 * 1024 * 1024
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
GEN = work() / 'lean'


class Failed(Exception):
    """The first argument is a general cause for the results, the second goes to the private log."""


def lean(*cmd, left):
    env = dict(os.environ, LEAN_PATH=f"{ROOT / '.lake/build/lib/lean'}:{GEN}")
    try:
        r = sp.run([str(c) for c in cmd], capture_output=True, text=True, env=env, timeout=max(1, left))
    except sp.TimeoutExpired:
        raise Failed('time limit')
    if resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss > LIMIT_KB:
        raise Failed('memory limit')
    if r.returncode:
        raise Failed('Lean refuses a file', r.stdout + r.stderr)
    return r.stdout


def signature(c):
    ty = lambda k: f"{WIDTH[k]} {'true' if k[0] == 'i' else 'false'}"
    ps = [f".region {'false' if p['mode'] == 'in' else 'true'}" if p['kind'] == 'region' else f".int {ty(p['kind'])}" for p in c['params']]
    res = 'none' if c['returns'] == 'void' else f"some ({ty(c['returns']).replace(' ', ', ')})"
    return f"\ndef signature : Signature where\n  params := [{', '.join(ps)}]\n  result := {res}\n  stack := {calls.STACK}\n"


def case_line(c):
    j = lambda xs: ','.join(xs) or '-'
    return ' '.join([j(f'{r:x}' for r in c.before[:13]), f'{c.nzcv:x}', f'{c.sp:x}', f'{calls.RET:x}', j(f'{x:x}' for x in c.scalars),
                     j(f'{a:x}' for a in c.addr), j(bytes(r).hex() or '.' for r in c.regions)])


def witness(mod, con, fid, c):
    """A kernel-checked proof that the entry conditions can be met, for one frozen input."""
    word = lambda x, n: f'{x:#x}#{n}'
    regions = ', '.join('[' + ', '.join(word(b, 8) for b in r) + ']' for r in c.regions)
    return f"""import CortexM.Machine.Entry
import {mod}
import {con}
open CortexM.Machine {mod}
theorem callable : Callable image signature {fid}.contract :=
  ⟨⟨[{', '.join(word(x, 64) for x in c.scalars)}], [{regions}]⟩,
   ⟨[{', '.join(word(a, 32) for a in c.addr)}], {word(c.sp, 32)}, {word(calls.RET, 32)}⟩, by decide +kernel, by decide +kernel⟩
#print axioms callable
"""


def one(job):
    """One function on one profile. Returns its row for the evidence file."""
    profile, fid = job
    t0, row = time.time(), {'import': False, 'agree': 0, 'post': 0}
    left = lambda: LIMIT_S - (time.time() - t0)
    try:
        elf = work() / profile / fid / 'image.elf'
        if not elf.exists():
            raise Failed('build')
        im = Image(elf, profile).explore()
        s = im.summary()
        c = contract(fid)
        mod = f'Cohort.{profile.capitalize()}.{fid}'
        src = GEN / (mod.replace('.', '/') + '.lean')
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(lean_module(im, s, mod, signature(c)))
        checked = check_image.check(src.read_text(), elf.read_bytes())
        if isinstance(checked, str):
            raise Failed('the bytes of the image differ from the ELF', checked)
        row.update(elf_sha256=s['elf_sha256'], module_sha256=sha(src), bytes=checked, instructions=s['instructions'], functions=s['functions'],
                   indirect_calls=s['indirect_calls'], dead_indirect_calls=len(s['dead_indirect_calls']), jump_tables=s['jump_tables'], forms=len(s['forms']))
        (work() / profile / fid / 'import.json').write_text(json.dumps(
            {**s, 'insns': sorted(im.insn), 'succ': {str(k): sorted(v) for k, v in sorted(im.succ.items())},
             'names': {str(f): im.name(f) for f in sorted(im.reached)}}))
        con = GEN / f'Cohort/Contracts/{profile}_{fid}.lean'
        for f in (src, con):  # nothing from an earlier run is used
            f.with_suffix('.olean').unlink(missing_ok=True)
        lean('lean', '-R', GEN, '-o', src.with_suffix('.olean'), src, left=left())
        # contracts are used as frozen, and are not copied into this repository
        con.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(contract_dir(fid) / 'Contract.lean', con)
        lean('lean', '-R', GEN, '-o', con.with_suffix('.olean'), con, left=left())
        cs = [calls.Call(fid, k, c['params'], x) for k, x in enumerate(samples(fid, c['params']))]
        cases = work() / profile / fid / 'cases.txt'
        cases.write_text(' '.join(f'{a:x}' for a in sorted(im.insn)) + '\n' + '\n'.join(map(case_line, cs)) + '\n')
        out = lean(ROOT / '.lake/build/bin/replay', mod, f'Cohort.Contracts.{profile}_{fid}', f'{fid}.contract', cases, left=left()).split('\n')[:-1]
        if len(out) != len(cs):
            raise Failed('the replay stops early', '\n'.join(out))
        wit = src.with_name(f'{fid}_callable.lean')
        wit.write_text(witness(mod, f'Cohort.Contracts.{profile}_{fid}', fid, min(cs, key=lambda c: sum(map(len, c.regions)))))
        axioms = lean('lean', '-R', GEN, wit, left=left()).strip()
        if not axioms.endswith('does not depend on any axioms') and set(re.findall(r'[\w.]+', axioms.split('axioms:')[-1])) - AXIOMS:
            raise Failed('entry witness with other axioms', axioms)
        row['entry_witness'] = True
        ref = calls.Reference(profile, im.segs, s['ranges'], im.entry)
        why = collections.Counter()
        for x, l in zip(cs, out):
            u, m = ref.run(x), l.split(' ')
            if m[0] in ('pre', 'fits'):
                why[f'input refused: {m[0]}'] += 1; continue
            mem = [bytes.fromhex(h) for h in m[4].split(',')]
            diff = [n for n, bad in (('exit', u['exit'] != m[0]), ('registers', [int(r, 16) for r in m[2].split(',')] != u['regs']),
                                     ('flags', int(m[3]) != u['nzcv']), ('memory', mem != u['mem']), ('other memory', not u['rest'])) if bad]
            if diff:
                why[f"{' and '.join(diff)}: reference {u['exit']}, model {m[0]}"] += 1
            else:
                row['agree'] += 1
            row['post'] += m[0] == 'return' and m[5] == 'ok'
            if m[0] == 'return' and m[5] != 'ok':
                why[f'exit clause: {m[5]}'] += 1
            row['max_steps'] = max(row.get('max_steps', 0), int(m[1]))
        # the model has decoded every imported instruction and run the image
        row['import'] = True
        if why:
            row['causes'] = dict(why)
    except Exception as e:  # the cause of this row only
        why = e.cause if isinstance(e, Refused) else e.args[0] if isinstance(e, Failed) else f'the runner failed ({type(e).__name__})'
        row.update(agree=0, post=0, causes={why: 200})
        log = work() / profile / fid / 'error.txt'
        log.parent.mkdir(parents=True, exist_ok=True)
        log.write_text(traceback.format_exc())
    row['seconds'] = round(time.time() - t0, 1)
    row['peak_mb'] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024
    return profile, fid, row


def guarded(job):
    """`one` in a process of its own: its memory is measured alone, and if it dies, only this row is lost."""
    with cf.ProcessPoolExecutor(1) as ex:
        try:
            return ex.submit(one, job).result()
        except Exception as e:
            return *job, {'import': False, 'agree': 0, 'post': 0, 'causes': {f'the runner failed ({type(e).__name__})': 200}, 'seconds': 0, 'peak_mb': 0}


def totals(res, n):
    return {p: {'functions': n, 'measure2_import': sum(r['import'] for r in rs.values()), 'measure3_agree': sum(r['agree'] == 200 for r in rs.values()),
                'samples_agree': sum(r['agree'] for r in rs.values()), 'contract_holds_on_all_samples': sum(r['post'] == 200 for r in rs.values()),
                'entry_witness': sum(r.get('entry_witness', False) for r in rs.values()), 'samples': 200 * n} for p, rs in res.items()}


def main():
    ids = sys.argv[1:]
    want = [f['id'] for f in functions() if not ids or f['id'] in ids]
    if not manifest().exists():  # a side that was never built: this build makes the manifest
        sp.run([sys.executable, ROOT / 'tools/cohort/build.py', *want])
    man = json.loads(manifest().read_text())
    if any(not (e := work() / p / f / 'image.elf').exists() or sha(e) != man['images'][p].get(f, {}).get('elf_sha256') for p in PROFILES for f in want):
        sp.run([sys.executable, ROOT / 'tools/cohort/build.py', *want])
    for p in PROFILES:
        for f in want:
            e = work() / p / f / 'image.elf'
            if e.exists() and sha(e) != man['images'][p].get(f, {}).get('elf_sha256'):
                raise SystemExit(f'{p} {f}: this build is not the one of the manifest')
    sp.run(['lake', 'build', 'replay', 'CC2Lean', 'CortexM.Machine.Entry'], cwd=ROOT, check=True, stdout=sp.DEVNULL)
    res = {p: {} for p in PROFILES}
    def write(measured):
        f = evidence() / f'cohort-{side()}.json'
        text = json.dumps({'cohort': man['cohort'], 'side': man['side'], 'manifest_sha256': sha(manifest()), 'reference': 'Unicorn 2.1.4', **measured,
            'limits': {'seconds': LIMIT_S, 'memory_kb': LIMIT_KB, 'parallel': 2}, 'totals': totals(res, len(want)), 'functions': res}, indent=1, sort_keys=True) + '\n'
        f.with_suffix('.tmp').write_text(text)
        f.with_suffix('.tmp').replace(f)
    with cf.ThreadPoolExecutor(2) as ex:
        for x in cf.as_completed([ex.submit(guarded, (p, f)) for p in PROFILES for f in want]):
            p, f, row = x.result()
            res[p][f] = row
            if not ids:
                write({'unfinished': True})
            print(p, f, 'import', 'yes' if row['import'] else 'NO', 'agree', row['agree'], 'contract', row['post'], f"{row['seconds']} s",
                  row.get('causes', ''), flush=True)
    total = totals(res, len(want))
    print('\n| Profile | Import (measure 2) | Agreement (measure 3) | Samples that agree | Contract holds on all samples | Entry witness |\n|---|---|---|---|---|---|')
    for p, t in total.items():
        print(f"| {p} | {t['measure2_import']}/{len(want)} | {t['measure3_agree']}/{len(want)} | {t['samples_agree']}/{t['samples']} | {t['contract_holds_on_all_samples']}/{len(want)} | {t['entry_witness']}/{len(want)} |")
    if not ids:
        write({})


if __name__ == '__main__':
    main()

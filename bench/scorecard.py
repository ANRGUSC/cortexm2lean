#!/usr/bin/env python3
"""The scorecard rows of CortexM2Lean on the development half, from the files in evidence/ and the frozen counts, nothing else.

    python3 bench/scorecard.py            writes docs/scorecard.md, evidence/scorecard-dev.json and the results table of README.md
    python3 bench/scorecard.py --check    fails if one of them differs from the evidence
    python3 bench/scorecard.py --rows DIR --commit SHA    also writes one result file per profile in the hub's format

Measures and profiles are never added up or averaged. A missing evidence file reads "not measured"."""
import argparse, collections, json, pathlib, sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
PROFILES = {'armv6m': 'ARMv6-M', 'armv7m': 'ARMv7-M'}
LABELS = ['unconditional', 'start-data', 'restricted', 'conditional', 'contradicted', 'unsupported', 'inconclusive']
OPEN = ('unsupported', 'inconclusive')  # the labels that have a cause
PROGRAMS = ['PD1', 'PD2', 'PD3', 'CD1', 'CD2']  # the five development programs of the frozen list for Cortex-M
SAMPLES, VECTORS = 200, 64
LIMITS = {'cores': 2, 'memory_mb': 6144, 'parallel': 2, 'seconds': 300}  # those of the scorecard
URL = 'https://github.com/ANRGUSC/cortexm2lean'


def load(path):
    p = ROOT / path
    return json.loads(p.read_text()) if p.exists() else None


def count(n, d):
    return {'count': n, 'of': d, 'percent': round(100 * n / d, 1)}


def limit_note(got):
    """What the run allowed that differs from the scorecard's limits, in words, or None."""
    got = dict(got)
    if 'memory_kb' in got:
        got['memory_mb'] = got.pop('memory_kb') // 1024
    bad = [f'{got[k]} {k} instead of {LIMITS[k]}' for k in LIMITS if k in got and got[k] != LIMITS[k]]
    return ', '.join(bad).replace('seconds', 'seconds per function', 1) or None


def proof_note(pro, profile):
    """The limits of the proof run, and how many rows are still from a quicker run (`limits` is missing or lower there)."""
    quick = sum(x.get('limits', {}).get('seconds', x.get('limit_s', 0)) < LIMITS['seconds'] for x in pro['functions'][profile].values())
    return limit_note(pro['limits']) or (f'60 seconds or less instead of {LIMITS["seconds"]} for {quick} of the unproved functions' if quick else None)


def short(cause):
    """Causes that quote a proof state, an address or a tactic are given in general words."""
    if cause.startswith('at ') or 'enumeration' in cause or 'failed with' in cause:
        return 'a proof step failed'
    return cause


def functions(profile, cohort, proofs, manifest):
    ids = sorted(manifest['images'][profile])
    rows = {}
    for f in ids:
        r = {}
        if cohort:
            c = cohort['functions'][profile].get(f, {})
            r.update({'import': c.get('import', False), 'agree': c.get('agree', 0)})
        if proofs:
            p = proofs['functions'][profile].get(f, {'label': 'inconclusive', 'cause': 'no result'})
            if p['label'] not in LABELS:
                raise SystemExit(f'{f}: unknown label {p["label"]}')
            r.update({'label': p['label'], 'admitted': SAMPLES if p['label'] == 'unconditional' else 0,
                      'cause': short(p.get('cause', 'an input on which the code breaks its documentation' if p['label'] == 'contradicted' else ''))})
        rows[f] = r
    return rows


def programs(profile, evidence):
    """The five programs. A proof counts only if it is about the frozen contract and holds for all its inputs."""
    rows = {p: {'label': 'inconclusive', 'assisted': False, 'cause': 'no proof'} for p in PROGRAMS}
    for key, v in evidence['programs'].items():
        pid = key.split()[0]
        if pid not in rows:
            raise SystemExit(f'{pid} is not in the frozen list')
        if profile[:5] + '-m' in v['profiles']:
            if v['frozen_contract']['proved']:
                rows[pid] = {'label': 'restricted' if v['restricted'] else 'unconditional', 'assisted': not v.get('automatic', False), 'cause': ''}
        elif rows[pid]['label'] == 'inconclusive' and not any(k.split()[0] == pid and profile[:5] + '-m' in w['profiles'] for k, w in evidence['programs'].items()):
            rows[pid] = {'label': 'unsupported', 'assisted': False, 'cause': f'the frozen image is {v["code"]} code'}
    return rows


def build():
    man, cov, coh, pro, prg = (load(p) for p in ('bench/manifest.json', 'evidence/instruction-coverage.json', 'evidence/cohort-dev.json',
                                                 'evidence/proofs-dev.json', 'evidence/programs-dev.json'))
    out = {'scorecard': 1.1, 'scorecard_date': '2026-12-31', 'tool': 'CortexM2Lean', 'side': 'development', 'made_by': 'bench/scorecard.py', 'profiles': {}, 'held_out': 'not run'}
    for p, name in PROFILES.items():
        total = load(f'tests/machine/profiles/{p}.json')['count']
        r = {'name': name}
        if cov:
            t = cov['profiles'][p]['table']
            r['forms'] = {'total': total, 'modelled': sum(x['modelled'] for x in t),
                          'validated': sum(x['modelled'] and x['vectors'] >= VECTORS and x['agreed'] == x['vectors'] for x in t)}
        fs = r['functions'] = functions(p, coh, pro, man)
        n = len(fs)
        if prg:
            r['programs'] = programs(p, prg)
        v = lambda f: sum(map(f, fs.values()))
        m = r['measures'] = {}
        m['1'] = {**count(r['forms']['validated'], total), 'modelled_only': r['forms']['modelled'] - r['forms']['validated']} if cov else None
        m['2'] = count(v(lambda x: x['import']), n) if coh else None
        m['3'] = count(v(lambda x: x['import'] and x['agree'] == SAMPLES), n) if coh else None
        m['4'] = {**count(v(lambda x: x['label'] == 'unconditional'), n), 'labels': {k: v(lambda x: x['label'] == k) for k in LABELS},
                  'causes': dict(sorted(collections.Counter(x['cause'] for x in fs.values() if x['label'] in OPEN).items(), key=lambda c: (-c[1], c[0])))} if pro else None
        full = [x for x in r.get('programs', {}).values() if x['label'] == 'unconditional']
        m['5'] = {'automatic': count(sum(not x['assisted'] for x in full), len(PROGRAMS)), 'assisted': count(sum(x['assisted'] for x in full), len(PROGRAMS))} if prg else None
        m['6'] = count(v(lambda x: x['admitted']), SAMPLES * n) if pro else None
        r['limits'] = {'scorecard': LIMITS, 'measures 2 and 3': limit_note(coh['limits']) if coh else None, 'measures 4 and 6': proof_note(pro, p) if pro else None}
        over = [x['label'] for x in pro['functions'][p].values() if x.get('peak_mb', 0) > LIMITS['memory_mb']] if pro else []
        r['over_memory_limit'] = {'functions': len(over), 'proved': over.count('unconditional')}
        r['check_seconds'] = max((x.get('check_seconds', 0) for x in pro['functions'][p].values()), default=0) if pro else 0
        out['profiles'][p] = r
    return out


def cell(m):
    return f"{m['count']}/{m['of']} ({m['percent']}%)" if m else 'not measured'


def table(head, rows):
    return '\n'.join('| ' + ' | '.join(map(str, r)) + ' |' for r in [head, ['---'] * len(head), *rows])


TRUST = [
    ('Compiler', 'covered', 'Proofs are about the bytes of the linked ELF, bound by SHA-256. The compiler, the linker and the runtime helpers they add need not be trusted.'),
    ('Calling convention (ABI)', 'covered', 'Arguments and results by the Arm procedure call standard, r4 to r11 and SP restored. Structs passed by value can\'t be stated.'),
    ('Stack', 'assumed', '8192 bytes are free below SP at the call.'),
    ('Runtime and host', 'covered', 'The C runtime inside the program images is proved with them. For `echo`, the host puts the arguments into RAM before reset.'),
    ('Memory', 'covered', 'Every access is checked. Memory outside the writable ranges and the call\'s stack is unchanged. A read-only region may be written if it is restored before the return.'),
    ('Memory layout', 'assumed', 'Regions and stack are ordinary RAM at addresses that don\'t overlap, and none is at address 0. That includes empty regions.'),
    ('Processor settings', 'assumed', 'As after reset: division by zero gives 0, and ARMv7-M allows unaligned word access.'),
    ('Interrupts', 'covered', 'In the SysTick program, at every instruction boundary at least 29 instructions after the last one.'),
    ('Interrupts during a function call', 'assumed', 'None changes the call\'s memory.'),
    ('Peripherals', 'assumed', 'A read can return any value and a write is recorded. A write has no other effect in the model.'),
    ('Instruction set', 'covered', 'All integer forms of both profiles (measure 1). The model was compared with two emulators, not with silicon.'),
    ('DSP, floating point, coprocessor, Armv8-M', 'unsupported', 'Refused.'),
    ('Several cores, DMA', 'unsupported', 'Not modelled.'),
    ('Time and cycles', 'unsupported', 'Not modelled. The interrupt gaps count instructions.'),
]

NAMES = {'1': 'Instruction semantics', '2': 'Exact-byte import', '3': 'Reference agreement', '4': 'Checked functional properties', '6': 'Proof admission'}


def page(d):
    ps = list(d['profiles'].values())
    ms = [p['measures'] for p in ps]
    t = ['# Scorecard, development half', '',
         '*Made by `bench/scorecard.py` from the files in `evidence/`. Don\'t edit it by hand.*', '',
         'Six measures of the CC2Lean scorecard, version 1.1, on the 50 shared development functions and 5 development programs. '
         'The two profiles are separate rows, and nothing is averaged. **Held-out half: not run yet.**', '',
         'Version 1.1 was adopted on 2026-12-31, after development results were known. It changes one thing: functions proved from the start data of their image are '
         'a class of their own, `start-data`, shown beside measure 4 and never added to it.', '',
         table(['Profile', '1 Instruction semantics', '1, modelled only', '2 Exact-byte import', '3 Reference agreement', '4 Checked properties',
                '5 Complete guarantees, automatic', '5, assisted', '6 Proof admission'],
               [[f"**{p['name']}**", cell(m['1']), m['1']['modelled_only'] if m['1'] else 'not measured', cell(m['2']), cell(m['3']), cell(m['4']),
                 cell(m['5'] and m['5']['automatic']), cell(m['5'] and m['5']['assisted']), cell(m['6'])] for p, m in zip(ps, ms)]), '']
    for p in ps:
        for k in ('measures 2 and 3', 'measures 4 and 6'):
            if p['limits'][k]:
                t += [f"- **{p['name']}, {k}:** run with {p['limits'][k]}."]
        o = p['over_memory_limit']
        if o['functions']:
            t += [f"- **{p['name']}, memory:** {o['functions']} functions used more than the limit of 6 GB, which Lean's own setting doesn't enforce strictly. {o['proved']} of them count as proved."]
    t += ['- **Modelled only** counts forms in the model with fewer than 64 agreeing vectors.',
          '- **Assisted** means that an agent wrote the proof for this program. Lean checks it like any other.', '',
          '## Labels of measure 4', '']
    if all(m['4'] for m in ms):
        t += [table(['Profile', *LABELS], [[p['name'], *m['4']['labels'].values()] for p, m in zip(ps, ms)]), '',
              'Contradicted means that Lean checked a proof that the code breaks its contract on some input, because the original code disagrees with its own documentation. '
              'The input can be given by hand (`evidence/proofs-dev.json` says which). '
              'Unconditional proofs hold for any values of writable globals. '
              'Start-data means that the theorem has exactly one premise, the same for every function: every writable section of the ELF, whole, holds its start values at the call. It says nothing about other states, '
              'and nothing checks that a caller is in such a state. The judge gives this label to that one statement only. The same claim with another list, or behind hypotheses, is conditional and is not counted. A theorem of any other form is refused.', '',
              'The 5 minutes cover proof, witness and search for a counterexample. After that, a separate process checks each finished theorem once more. '
              + ' '.join(f"On {p['name']} this took at most {p['check_seconds']} seconds." for p in ps), '',
              'Causes of the unsupported and inconclusive rows:', '']
        causes = sorted({c for m in ms for c in m['4']['causes']}, key=lambda c: (-sum(m['4']['causes'].get(c, 0) for m in ms), c))
        t += [table(['Cause', *(p['name'] for p in ps)], [[c, *(m['4']['causes'].get(c, 0) for m in ms)] for c in causes]), '']
    else:
        t += ['Not measured.', '']
    t += ['## Programs of measure 5', '']
    if all(m['5'] for m in ms):
        t += [table(['Program', *(p['name'] for p in ps)],
                    [[g, *(x['label'] + (', assisted' if x['assisted'] else '') + (f" ({x['cause']})" if x['cause'] else '') for x in (p['programs'][g] for p in ps))] for g in PROGRAMS]), '',
              'PD1 is `echo` from sbase, CD1 a blinking LED and CD2 the same timed by SysTick ([details](embedded.md)). For `echo` the frozen contract covers up to 7 arguments of at most 256 bytes in all.', '']
    else:
        t += ['Not measured.', '']
    t += ['## Reproduce', '',
          table(['Measure', 'Command', 'Evidence'], [
              ['1', '`lake build thumb && python3 tests/machine/coverage.py .lake/build/bin/thumb`', '`evidence/instruction-coverage.json`'],
              ['2 and 3', '`python3 bench/run.py`', '`evidence/cohort-dev.json`'],
              ['4 and 6', '`python3 bench/prove.py`, after `bench/run.py`', '`evidence/proofs-dev.json`'],
              ['5', '`lake build Stm32 Programs && lake env lean tests/embedded/Axioms.lean`, then `tools/embedded/frozen.sh` for the frozen contracts', '`evidence/programs-dev.json`'],
              ['this page', '`python3 bench/scorecard.py`', '`evidence/scorecard-dev.json`, one line per function'],
          ]), '',
          'Measures 2, 3, 4 and 6 need the frozen cohort, which is not in this repository ([setup](cohort.md#reproduce)).', '',
          '## Covered, assumed, unsupported', '', table(['Part', 'Status', 'What that means'], TRUST), '',
          'Trusted in every row: Lean\'s kernel with the axioms `propext`, `Classical.choice` and `Quot.sound`, the statement of the contract, the instruction model, and the reading of the ELF, '
          'which a second reader without shared code checks byte by byte.', '',
          '## Limits', '',
          '- Development results only. The tool was built while looking at these functions, so the held-out half can come out lower.',
          '- Measure 3 is a test on 200 inputs for each function, not a proof.',
          '- The contracts follow the documentation of the original code. An agent wrote them and another one reviewed them.', '']
    return '\n'.join(t)


def readme(d):
    """README.md with the table between its two markers made again."""
    ps = list(d['profiles'].values())
    row = lambda what, f: [what, *(f(p['measures']) for p in ps)]
    five = lambda m: cell(m['5'] and m['5']['assisted'])
    t = table(['', *(p['name'] for p in ps)], [
        row('Instruction forms modelled and tested', lambda m: cell(m['1'])),
        row('Functions imported from their ELF', lambda m: cell(m['2'])),
        row('Functions that agree with an emulator on 200 inputs each', lambda m: cell(m['3'])),
        row('Functions proved automatically', lambda m: cell(m['4'])),
        row('Functions proved from the start data of their image, a separate class', lambda m: cell(m['4'] and count(m['4']['labels']['start-data'], m['4']['of']))),
        row('Programs proved from reset, with an agent-written proof', five)])
    if any(p['limits']['measures 4 and 6'] for p in ps):
        t += "\n\nSome of the unproved functions had less time than the scorecard allows, so this row can still rise ([details](docs/scorecard.md))."
    old = (ROOT / 'README.md').read_text()
    a, _, rest = old.partition('<!-- results -->\n')
    _, _, b = rest.partition('<!-- end of results -->\n')
    return f'{a}<!-- results -->\n{t}\n<!-- end of results -->\n{b}'


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument('--check', action='store_true')
    a.add_argument('--rows', type=pathlib.Path)
    a.add_argument('--commit')
    a = a.parse_args()
    d = build()
    for path, text in (('evidence/scorecard-dev.json', json.dumps(d, indent=1) + '\n'), ('docs/scorecard.md', page(d)), ('README.md', readme(d))):
        if not a.check:
            (ROOT / path).write_text(text)
        elif not (ROOT / path).exists() or (ROOT / path).read_text() != text:
            sys.exit(f'{path} differs from the evidence: run bench/scorecard.py')
    if a.rows:
        if not a.commit:
            sys.exit('--rows needs --commit')
        a.rows.mkdir(parents=True, exist_ok=True)
        for p, r in d['profiles'].items():
            row = {'scorecard': d['scorecard'], 'scorecard_date': d['scorecard_date'], 'tool': d['tool'], 'profile': r['name'], 'side': d['side'], 'commit': a.commit,
                   'command': 'python3 tests/machine/coverage.py .lake/build/bin/thumb; python3 bench/run.py; python3 bench/prove.py; lake build Stm32 Programs',
                   'evidence': f'{URL}/tree/{a.commit}/evidence', **{k: r[k] for k in ('forms', 'functions', 'programs') if k in r}}
            (a.rows / f'cortexm2lean-{p}-dev.json').write_text(json.dumps(row, indent=1) + '\n')


if __name__ == '__main__':
    main()

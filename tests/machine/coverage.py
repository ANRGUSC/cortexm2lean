"""Validate the Lean machine model and write or check evidence/instruction-coverage.json.

coverage.py THUMB          decoder check, vectors from both emulators, replay, comparison with the JSON file
coverage.py THUMB --write  the same, but writes the JSON file and the pinned sample
coverage.py THUMB --sample only replays the pinned sample, without an emulator"""
import collections, json, pathlib, subprocess, sys, tempfile
import check_decode
from forms import HERE, Profile

OUT = HERE.parents[1] / 'evidence' / 'instruction-coverage.json'
SAMPLE = HERE / 'sample.txt'
NOTES = {
    'YIELD': 'qemu runs the next instruction in the same step, so a NOP follows',
    'WFI': 'with a pending interrupt under PRIMASK, the only case that finishes in qemu',
    'STREX': 'most after a matching LDREX, the rest without; an unaligned STREX without one is not compared (qemu does not fault)',
    'BKPT': 'compared as a hard fault at the address of the BKPT, the immediate comes from the generator',
    'UDF': 'compared as an undefined-instruction fault, the immediate comes from the generator',
    'MRS': 'EPSR reads as 0', 'MSR': 'ARMv6-M: the Q flag that qemu keeps is not compared'}

def replay(thumb, path):
    r = subprocess.run([thumb, 'replay', str(path)], capture_output=True, text=True)
    tab = {}
    for l in r.stdout.splitlines():
        f, p, n, k = l.split(); tab[p, f] = (int(n), int(k))
    print(r.stderr.strip()[-3000:]); return tab

def main():
    thumb = str(pathlib.Path(sys.argv[1]).resolve())
    if '--sample' in sys.argv:
        t = replay(thumb, SAMPLE); bad = [k for k, (n, a) in t.items() if n != a]
        print(sum(n for n, _ in t.values()), 'sample vectors'); return bool(bad) or len(t) < 307
    if check_decode.main(thumb, 300000): return 1
    with tempfile.TemporaryDirectory() as d:
        path = pathlib.Path(d) / 'vectors.txt'
        subprocess.run([sys.executable, str(HERE / 'vectors.py'), str(path)], check=True)
        lines = path.read_text().splitlines(); tab = replay(thumb, path)
    src = collections.Counter(); first = {}
    for l in lines:
        w = l.split(' ', 3); ref = 'unicorn' if w[2] != '0' else 'qemu'
        src[w[1], w[0], ref] += 1; first.setdefault((w[1], w[0]), l)
    doc = {'about': 'Per form of the two profiles: modelled, vectors compared, vectors agreed. Made by tests/machine/coverage.py.',
           'references': {'unicorn': '2.1.4, Cortex-M0 and Cortex-M3', 'qemu': 'qemu-system-arm 8.2, Cortex-M0 (microbit) and Cortex-M3 (mps2-an385), single steps'},
           'profiles': {}}
    for name in ('v6m', 'v7m'):
        p = Profile(name); rows = []
        for f in p.forms:
            n, a = tab.get((name, f['id']), (0, 0))
            row = {'id': f['id'], 'modelled': a > 0, 'vectors': n, 'agreed': a,
                   'unicorn': src[name, f['id'], 'unicorn'], 'qemu': src[name, f['id'], 'qemu']}
            key = f['id'].split('.')[0]
            note = NOTES.get({'WFE': 'YIELD', 'STREXB': 'STREX', 'STREXH': 'STREX'}.get(key, key))
            if note: row['note'] = note
            rows.append(row)
        n, a = tab.get((name, 'exception_return'), (0, 0))
        doc['profiles']['arm' + name] = {'forms': len(rows), 'modelled': sum(r['modelled'] for r in rows),
            'forms_with_64_agreeing_vectors': sum(r['agreed'] == r['vectors'] >= 64 for r in rows),
            'vectors': sum(r['vectors'] for r in rows), 'agreed': sum(r['agreed'] for r in rows),
            'exception_return': {'vectors': n, 'agreed': a}, 'table': rows}
        print(name, {k: v for k, v in doc['profiles']['arm' + name].items() if k != 'table'})
    text = json.dumps(doc, indent=1) + '\n'
    if '--write' in sys.argv:
        OUT.parent.mkdir(exist_ok=True); OUT.write_text(text); SAMPLE.write_text('\n'.join(first.values()) + '\n')
    elif OUT.read_text() != text: print('evidence/instruction-coverage.json differs from this run'); return 1
    return any(q['agreed'] != q['vectors'] or q['modelled'] != q['forms'] or q['forms_with_64_agreeing_vectors'] != q['forms']
               for q in doc['profiles'].values())

if __name__ == '__main__': sys.exit(main())

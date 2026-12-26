#!/usr/bin/env python3
"""Build the cohort functions as static linked Thumb images: build.py [ID ...]
Compiler flags are those of the frozen kit (kit/check.py). Writes ELFs to the work folder and the manifest (bench/manifest.json for the development side)."""
import json, os, pathlib, re, subprocess as sp, sys, traceback
from common import *

CLANG = os.environ.get('CLANG', '/usr/bin/clang')
LLD = os.environ.get('LLD', '/usr/bin/ld.lld')


class Failed(Exception):
    """The first argument is a general cause for the manifest, the second the messages for the private log."""


def run(cmd, **kw):
    r = sp.run([str(c) for c in cmd], capture_output=True, text=True, **kw)
    if r.returncode:
        raise Failed(f'{pathlib.Path(str(cmd[0])).name} fails', r.stderr + r.stdout)
    return r.stdout


def runtime(target):
    lib = pathlib.Path(run(['rustc', '--print', 'sysroot']).strip()) / 'lib/rustlib' / target / 'lib'
    rl, = lib.glob('libcompiler_builtins-*.rlib')
    return rl


def cflags(f, c, d):
    k, src = cohort() / 'kit', sources()
    rd = run([CLANG, '-print-resource-dir']).strip() + '/include'
    inc = ['-I' + str(d / x[2:] if x.startswith('@/') else (src / f['project'] / x).resolve()) for x in c.get('include', [])]
    return ['-std=gnu11', '-ffreestanding', '-nostdinc', '-isystem', k / 'support/include', '-isystem', rd, '-DNDEBUG',
            *['-D' + x for x in c.get('defines', [])], *inc, '-w']


def build(f, profile):
    fid, target = f['id'], PROFILES[profile]
    d, c, out = contract_dir(fid), contract(fid), work() / profile / fid
    out.mkdir(parents=True, exist_ok=True)
    sym, elf = f'cc2lean_{fid}', out / 'image.elf'
    elf.unlink(missing_ok=True)
    if (d / 'shim.rs').exists():
        shim = d / 'shim.rs'
        rflags = ['--edition=2021', '--crate-type=staticlib', '-Cpanic=abort', '-Copt-level=s', '--target', target, '-Awarnings']
        run(['rustc', *rflags, f'--remap-path-prefix={d}=/contract', shim, '-o', out / 'shim.a'])
        inputs = [out / 'shim.a']
        shown = rflags
    else:
        shim, base = d / 'shim.c', cflags(f, c, d)
        cc = [CLANG, '-Os', '-fno-builtin', f'--target={target}', *base]
        run([*cc, '-c', shim, '-o', out / 'shim.o'])
        run([*cc, '-c', cohort() / 'kit/support/support.c', '-o', out / 'support.o'])
        inputs = [out / 'shim.o', out / 'support.o', runtime(target)]
        shown = ['-Os', '-fno-builtin', f'--target={target}', '-std=gnu11', '-ffreestanding', '-nostdinc', '-DNDEBUG',
                 *['-D' + x for x in c.get('defines', [])], '-w']
    link = [LLD, '-static', '--gc-sections', '--build-id=none', '--error-limit=0', '-T', BENCH / 'image.ld', '-e', sym, '-u', sym, *inputs, '-o', elf]
    r = sp.run([str(x) for x in link], capture_output=True, text=True)
    absent = sorted(set(re.findall(r'undefined symbol: (\S+)', r.stderr)))
    if r.returncode and not absent:
        raise Failed('ld.lld fails', r.stderr)
    if absent:  # operating system calls of functions that the entry may never reach
        run([*link, *[f'--defsym={x}={ABSENT:#x}' for x in absent]])
    return {'lang': f['lang'], 'project': f['project'], 'source_sha256': f['source_sha256'], 'shim_sha256': sha(shim),
            'contract_sha256': sha(d / 'Contract.lean'), 'samples_sha256': sha(cohort() / 'samples' / f'{fid}.bin'),
            'flags': shown, 'elf_sha256': sha(elf), 'elf_bytes': elf.stat().st_size, 'absent_symbols': absent}


def public(man):
    """The manifest of a side that is not public: ids, hashes, sizes and general causes, without names of projects, symbols or macros."""
    row = lambda r: {**{k: v for k, v in r.items() if k not in ('project', 'flags', 'absent_symbols')},
                     **({'absent_symbols': len(r['absent_symbols'])} if 'absent_symbols' in r else {})}
    return {**{k: v for k, v in man.items() if k != 'projects'}, 'images': {p: {f: row(r) for f, r in rs.items()} for p, rs in man['images'].items()}}


def main():
    ids = sys.argv[1:]
    man = {'cohort': listing()['cohort'], 'side': side(),
           'tools': {'clang': run([CLANG, '--version']).split('\n')[0], 'lld': run([LLD, '--version']).strip(),
                     'rustc': run(['rustc', '-V']).strip()},
           'support_sha256': sha(cohort() / 'kit/support/support.c'), 'layout_sha256': sha(BENCH / 'image.ld'),
           'runtime_sha256': {p: sha(runtime(t)) for p, t in PROFILES.items()},
           'projects': {n: {'url': p['url'], 'commit': p['commit']} for n, p in listing()['projects'].items()},
           'images': {p: {} for p in PROFILES}}
    bad = 0
    for p in PROFILES:
        for f in functions():
            if ids and f['id'] not in ids:
                continue
            try:
                man['images'][p][f['id']] = build(f, p)
            except Exception as e:
                bad += 1
                why = e.args[0] if isinstance(e, Failed) else f'the build script failed ({type(e).__name__})'
                man['images'][p][f['id']] = {'error': why}
                log = work() / p / f['id'] / 'build.log'
                log.parent.mkdir(parents=True, exist_ok=True)
                log.write_text(traceback.format_exc())
                (log.parent / 'image.elf').unlink(missing_ok=True)
                print(p, f['id'], 'FAILED:', why, f'(messages in {log})')
    for p in PROFILES:
        print(p, sum('elf_sha256' in x for x in man['images'][p].values()), 'of', len(man['images'][p]), 'built')
    if not ids or not manifest().exists():
        if side() != 'dev':  # the full one stays private
            (work() / f'manifest-{side()}-full.json').write_text(json.dumps(man, indent=1, sort_keys=True) + '\n')
            man = public(man)
        manifest().write_text(json.dumps(man, indent=1, sort_keys=True) + '\n')
    sys.exit(bool(bad))


if __name__ == '__main__':
    main()

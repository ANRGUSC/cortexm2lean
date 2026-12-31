import subprocess as sp, sys, json, pathlib, os, tempfile
for n in sys.argv[1:]:
    for p in ('armv6m', 'armv7m'):
        o = tempfile.mkdtemp()
        r = sp.run([sys.executable, '-m', 'tools.prove', '--elf', f'scratch/elf/{n}-{p}.elf', '--profile', p, '--signature', f'scratch/c/{n}.json',
            '--contract', f'scratch/c/{n}.lean', '--name', f'{n}.contract', '--out', o], capture_output=True, text=True)
        t = (r.stdout + r.stderr).strip()
        open(os.path.join(os.environ.get('ADHOC_OUT', '/tmp'), f'{n}-{p}.txt'), 'w').write(f'exit {r.returncode}\n{t[-6000:]}\n')
        print(n, p, 'exit', r.returncode, 'proved' if r.returncode == 0 else 'not proved', flush=True)

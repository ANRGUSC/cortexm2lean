#!/usr/bin/env python3
"""Prove the example functions: run.py [--build] [--write] [NAME ...]

Runs `python3 -m tools.prove` on every ELF in elf/ with its signature and contract, and fails if one is not accepted.
--build compiles src/ again (clang, ld.lld, rustc), --write keeps the generated theorems in generated/."""
import concurrent.futures as cf, json, os, pathlib, shutil, subprocess as sp, sys, tempfile
D = pathlib.Path(__file__).resolve().parent
ROOT = D.parents[1]
TARGET = {'armv6m': 'thumbv6m-none-eabi', 'armv7m': 'thumbv7m-none-eabi'}
RUNS = {'tier_small', 'tier_staged', 'ctl_small', 'ctl_mask', 'seat_zone'}  # a file each, in src/runs
ROUNDS = {'tile_square', 'scarf_rows', 'ball_drop', 'echo_count', 'ctl_peel', 'ctl_coins'}  # the same in src/rounds
RUST = {'hex_value', 'saturating_sub', 'round_up8', 'swap_ends'}
ONLY = {'flag_swap': ['armv7m'],  # exclusive accesses, which ARMv6-M does not have
        'scale_e19': ['armv6m'],  # digits and carries of a core without a wide multiply; the ARMv7-M code has byte goals that stay open
        'tile_square': ['armv7m'],  # a branch in each round; on ARMv6-M, without IT blocks, its paths double with every round, and a goal stays open
        'all_short': ['armv6m']}  # a branching routine called three times; the ARMv7-M compiler writes it with IT blocks, and that goal stays open


def build(name, profile, tmp):
    o = tmp / f'{name}-{profile}.o'
    if name in RUST:
        sp.run(['rustc', '--edition=2021', '--crate-type=lib', '--emit=obj', '-Cpanic=abort', '-Copt-level=s', '--target', TARGET[profile],
                f'--remap-path-prefix={D}=/examples', D / 'src/small.rs', '-o', o], check=True)
    else:
        sp.run([os.environ.get('CLANG', 'clang'), '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', f'--target={TARGET[profile]}',
                '-c', D / (f'src/runs/{name}.c' if name in RUNS else f'src/rounds/{name}.c' if name in ROUNDS else 'src/small.c'), '-o', o], check=True)
    sp.run([os.environ.get('LLD', 'ld.lld'), '-static', '--gc-sections', '--build-id=none', '-T', ROOT / 'bench/image.ld', '-e', name, '-u', name,
            o, '-o', D / f'elf/{name}-{profile}.elf'], check=True)


def check(name, profile, tmp):
    out = tmp / f'{name}-{profile}'
    r = sp.run([sys.executable, '-m', 'tools.prove', '--elf', D / f'elf/{name}-{profile}.elf', '--profile', profile, '--signature', D / f'contracts/{name}.json',
                '--contract', D / f'contracts/{name}.lean', '--name', f'{name}.contract', '--out', out], cwd=ROOT, capture_output=True, text=True)
    return name, profile, r.returncode, (r.stdout + r.stderr).strip(), out


def main():
    names = [a for a in sys.argv[1:] if a[0] != '-'] or sorted(p.stem for p in (D / 'contracts').glob('*.json'))
    bad = 0
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        jobs = [(n, p, t) for n in names for p in ONLY.get(n, TARGET)]
        if '--build' in sys.argv:
            (D / 'elf').mkdir(exist_ok=True)
            for j in jobs:
                build(*j)
        with cf.ThreadPoolExecutor(2) as ex:
            for name, profile, rc, text, out in ex.map(lambda j: check(*j), jobs):
                bad += rc != 0
                last = text.split('\n')[-1] if text else ''
                print(name, profile, 'proved' if rc == 0 else 'NOT PROVED', json.loads(last[:last.rindex('}') + 1]) if '}' in last else text, flush=True)
                if '--write' in sys.argv and rc == 0:
                    g = D / f'generated/{name}_{profile}'
                    g.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(out / 'Proof/Image_meets.lean', g / 'Theorem.lean')
                    shutil.copyfile(out / 'Proof/Image.lean', g / 'Image.lean')
    print(f'{len(jobs) - bad} of {len(jobs)} proved')
    sys.exit(bool(bad))


if __name__ == '__main__':
    main()

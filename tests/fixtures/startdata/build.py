"""Builds the ELFs of ferry.c with clang and ld.lld: build.py [OUT]. They are kept here for tests/test_prove.py."""
import os, pathlib, subprocess as sp, sys, tempfile
D = pathlib.Path(__file__).resolve().parent
ROOT = D.parents[2]
TARGET = {'armv6m': 'thumbv6m-none-eabi', 'armv7m': 'thumbv7m-none-eabi'}
NAMES = {'free_seats': False, 'crossing_time': False, 'ramp_state': False, 'depth_after_sounding': True, 'depth_below_keel': True}  # with `berth`


def build(out, name, profile):
    local = NAMES[name]
    with tempfile.TemporaryDirectory() as t:
        o = pathlib.Path(t) / 'f.o'
        sp.run([os.environ.get('CLANG', 'clang'), '-Os', '-ffreestanding', '-ffunction-sections', *(['-DLOCAL'] if local else ['-fdata-sections'] if name != 'free_seats' else []),
                f'--target={TARGET[profile]}', '-c', D / 'ferry.c', '-o', o], check=True)
        sp.run([os.environ.get('LLD', 'ld.lld'), '-static', '--gc-sections', '--build-id=none', '-T', D / 'local.ld' if local else ROOT / 'bench/image.ld',
                '-e', name, '-u', name, *(['-u', 'berth'] if local else []), o, '-o', out / f'{name}-{profile}.elf'], check=True)


if __name__ == '__main__':
    out = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else D
    out.mkdir(parents=True, exist_ok=True)
    for n in NAMES:
        for p in TARGET:
            build(out, n, p)

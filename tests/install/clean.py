#!/usr/bin/env python3
"""Install as the documentation says, in an empty folder, and use the result: clean.py PACKAGE [--commit SHA]

PACKAGE is the sdist or wheel that stands in for the GitHub address. The commands are those of README.md and docs/install.md.
--commit tests the library as a Lake dependency, cloned from this repository at that commit (default: HEAD).
--no-apt leaves out the lines that install system packages."""
import argparse, pathlib, re, subprocess as sp, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
GITHUB = 'https://github.com/ANRGUSC/cortexm2lean'


def blocks(path):
    """The marked code blocks of a page: (file name or 'commands', text)."""
    return [(m[1] or 'commands', m[2]) for m in re.finditer(r'<!-- (?:file: (\S+)|commands) -->\n```\w*\n(.*?)```', (ROOT / path).read_text(), re.S)]


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument('package', type=pathlib.Path)
    a.add_argument('--commit', default='HEAD')
    a.add_argument('--no-apt', action='store_true')
    a = a.parse_args()
    commit = sp.check_output(['git', '-C', ROOT, 'rev-parse', a.commit], text=True).strip()
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)

        def sh(text, ok=True):
            """Run in the folder, with the environment that the quick start made."""
            print('$ ' + text.strip().replace('\n', '\n$ '), flush=True)
            activate = '[ ! -f .venv/bin/activate ] || . .venv/bin/activate\n'
            r = sp.run(['bash', '-euo', 'pipefail', '-c', activate + text], cwd=t, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
            print(r.stdout, flush=True)
            if ok != (r.returncode == 0):
                sys.exit(f'exit code {r.returncode}, expected {"0" if ok else "a refusal"}')
            return r.stdout

        def expect(text, *words):
            for w in words:
                if w not in text:
                    sys.exit(f'{w!r} is missing from the output')

        (_, quick), = blocks('README.md')
        if 'git+' + GITHUB not in quick:
            sys.exit('the quick start has no install line')
        quick = quick.replace('git+' + GITHUB, str(a.package.resolve()))
        if a.no_apt:
            quick = re.sub(r'^sudo apt-get.*\n', '', quick, flags=re.M)
        axioms = '"axioms": ["Classical.choice", "Quot.sound", "propext"]'
        expect(sh(quick), '"label": "unconditional"', axioms)
        sh('cortexm2lean doctor')

        print('== the library as a Lake dependency')
        for name, text in blocks('docs/install.md'):
            if name == 'commands':
                sh(text)
                continue
            if name == 'lakefile.toml':
                if GITHUB not in text or 'rev = "main"' not in text:
                    sys.exit('docs/install.md: the dependency is not as expected')
                text = text.replace(GITHUB, ROOT.as_uri()).replace('rev = "main"', f'rev = "{commit}"')
            (t / name).parent.mkdir(parents=True, exist_ok=True)
            (t / name).write_text(text)
        (t / 'lean-toolchain').write_bytes((ROOT / 'lean-toolchain').read_bytes())
        expect(sh('lake build'), "'clamp_correct' depends on axioms: [propext, Classical.choice, Quot.sound]")
        sh('cortexm2lean check Firmware/Image.lean demo/clamp_u32.elf')

        print('== a changed ELF, a wrong contract and a damaged file are refused')
        elf = (t / 'demo/clamp_u32.elf').read_bytes()
        code = bytes.fromhex('9042')  # cmp r0, r2
        if elf.count(code) != 1:
            sys.exit('the instruction to change was not found once')
        (t / 'demo/changed.elf').write_bytes(elf.replace(code, bytes.fromhex('8842')))  # cmp r0, r1
        (t / 'demo/cut.elf').write_bytes(elf[:100])
        spec = (t / 'demo/clamp_u32.lean').read_text()
        wrong = spec.replace('max lo.toNat', 'min lo.toNat')
        if wrong == spec:
            sys.exit('the contract was not changed')
        (t / 'demo/wrong.lean').write_text(wrong)
        run = 'cortexm2lean prove --elf demo/{} --profile armv7m --signature demo/clamp_u32.json --contract demo/{} --name clamp_u32.contract --out demo/no'
        expect(sh('cortexm2lean check Firmware/Image.lean demo/changed.elf', ok=False), 'REFUSED')
        for e, c in (('changed.elf', 'clamp_u32.lean'), ('clamp_u32.elf', 'wrong.lean')):
            out = sh(run.format(e, c), ok=False)
            expect(out, '"label": ')
            if 'unconditional' in out:
                sys.exit('a false claim was accepted')
        expect(sh('cortexm2lean inspect demo/cut.elf --profile armv7m', ok=False), 'unsupported')
        # the theorem of the downstream project fails too, once its image is that of the changed ELF
        sh('cortexm2lean import demo/changed.elf --profile armv7m --signature demo/clamp_u32.json --namespace Firmware.Image -o Firmware/Image.lean')
        expect(sh('lake build', ok=False), 'error')
    print('clean install: all steps passed')


if __name__ == '__main__':
    main()

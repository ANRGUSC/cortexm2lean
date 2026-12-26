"""The version comes from lakefile.toml. The wheel carries the Lean sources and the tools as they are in the repository,
under cortexm2lean/_tree, and `cortexm2lean setup` builds them on the user's machine."""
import pathlib, shutil, tomllib
from setuptools import setup
from setuptools.command.build_py import build_py

ROOT = pathlib.Path(__file__).resolve().parent
TREE = ['CortexM', 'CortexM.lean', 'CC2Lean.lean', 'CheckMain.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'LICENSE', 'licenses',
        'tools', 'tests/machine/profiles', 'examples/functions/elf/clamp_u32-armv7m.elf',
        'examples/functions/contracts/clamp_u32.json', 'examples/functions/contracts/clamp_u32.lean']


class Build(build_py):
    def run(self):
        super().run()
        dst = pathlib.Path(self.build_lib) / 'cortexm2lean/_tree'
        shutil.rmtree(dst, ignore_errors=True)
        for t in TREE:
            a, b = ROOT / t, dst / t
            b.parent.mkdir(parents=True, exist_ok=True)
            if a.is_dir():
                shutil.copytree(a, b, ignore=shutil.ignore_patterns('__pycache__', '*.pyc', 'SHA256SUMS'))
            else:
                shutil.copyfile(a, b)


setup(version=tomllib.loads((ROOT / 'lakefile.toml').read_text())['version'], cmdclass={'build_py': Build})

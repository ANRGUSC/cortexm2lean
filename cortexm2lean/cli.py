"""The `cortexm2lean` command: one front door to the tools of the repository.

An installed package carries the Lean sources and tools. `setup` copies them to a folder of the user and builds the Lean library
there. In a checkout of the repository, the checkout itself is used. CORTEXM2LEAN_HOME names another folder."""
import argparse, importlib.metadata as metadata, json, os, pathlib, re, runpy, shutil, subprocess as sp, sys, tomllib

HERE = pathlib.Path(__file__).resolve().parent
PROFILES = ('armv6m', 'armv7m')
TARGETS = ('CortexM.Prove', 'CC2Lean', 'checkproof')


def source():
    """The folder that holds the Lean sources and tools of this version."""
    return HERE / '_tree' if (HERE / '_tree').is_dir() else HERE.parent


def version():
    return tomllib.loads((source() / 'lakefile.toml').read_text())['version']


def home():
    if 'CORTEXM2LEAN_HOME' in os.environ:
        return pathlib.Path(os.environ['CORTEXM2LEAN_HOME']).expanduser().resolve()
    if source() == HERE.parent:
        return HERE.parent
    return pathlib.Path(os.environ.get('XDG_CACHE_HOME') or pathlib.Path.home() / '.cache') / 'cortexm2lean' / version()


def built(h):
    return (h / '.lake/build/bin/checkproof').exists() and all((h / '.lake/build/lib/lean' / (t.replace('.', '/') + '.olean')).exists() for t in TARGETS[:2])


def environment(h):
    """Tools run with the pinned Lean, also from a folder without a lean-toolchain file."""
    os.environ['ELAN_TOOLCHAIN'] = (h / 'lean-toolchain').read_text().strip()


def lean_version():
    try:
        r = sp.run(['lean', '--version'], capture_output=True, text=True)
    except OSError:
        return None
    m = re.search(r'version ([\w.-]+)', r.stdout)
    return m.group(1) if m else None


def setup(a):
    h, src = home(), source()
    if h != src:
        h.mkdir(parents=True, exist_ok=True)
        for x in src.iterdir():  # the build folder of an earlier setup stays
            if x.is_dir():
                shutil.rmtree(h / x.name, ignore_errors=True)
                shutil.copytree(x, h / x.name)
            else:
                shutil.copyfile(x, h / x.name)
    environment(h)
    if shutil.which('lake') is None:
        sys.exit('lake was not found: install elan from https://lean-lang.org/install/ first')
    r = sp.run(['lake', 'build', *TARGETS], cwd=h)
    if r.returncode:
        sys.exit('the Lean library did not build')
    print(f'ready: {h}')


def doctor(a):
    h = home()
    want = (source() / 'lean-toolchain').read_text().strip().split(':v')[-1]
    environment(source())
    rows = [('version', version(), True), ('Python', sys.version.split()[0], sys.version_info >= (3, 11))]
    got = lean_version()
    rows.append(('Lean', f'{got or "not found"} (needs {want})', got == want))
    for m in ('capstone', 'pyelftools'):
        try:
            rows.append((m, metadata.version(m), True))
        except metadata.PackageNotFoundError:
            rows.append((m, 'missing', False))
    rows.append(('library', f'{h}' + ('' if built(h) else ' is not built: run `cortexm2lean setup`'), built(h)))
    for name, text, ok in rows:
        print(f"{'ok ' if ok else 'BAD'} {name}: {text}")
    sys.exit(not all(r[2] for r in rows))


def tool(h, module, argv):
    """Run a tool of the repository as `python -m` would."""
    sys.path[:0] = [str(h), str(h / 'tools/cohort')]
    sys.argv = [module, *map(str, argv)]
    runpy.run_module(module, run_name='__main__')


def importer():
    sys.path[:0] = [str(source() / 'tools/cohort')]
    import importer as m
    return m


def explore(a):
    m = importer()
    try:
        im = m.Image(a.elf, a.profile).explore()
        return m, im, im.summary()
    except (m.Refused, OSError, ValueError, m.struct.error, m.ELFError) as e:
        print(f'unsupported: {e}', file=sys.stderr)
        sys.exit(2)


def do_import(a):
    if not re.fullmatch(r'[A-Za-z_]\w*(\.[A-Za-z_]\w*)*', a.namespace):
        sys.exit('the namespace must be a Lean name such as My.Image')
    m, im, s = explore(a)
    extra = ''
    if a.signature:
        sys.path[:0] = [str(source())]
        from tools.prove.core import signature
        extra = signature(json.loads(a.signature.read_text()))
    a.output.write_text(m.lean_module(im, s, a.namespace, extra), encoding='utf-8')
    print(json.dumps({'output': str(a.output), 'elf_sha256': s['elf_sha256'], 'instructions': s['instructions'], 'functions': s['functions']}))


def inspect(a):
    _, im, s = explore(a)
    print(json.dumps({**s, 'entry': f"{im.name(s['entry'])} at {s['entry']:#x}", 'reached': [im.name(f) for f in sorted(im.reached)],
                      'ranges': [{**r, 'addr': hex(r['addr'])} for r in s['ranges']]}, indent=1))


def check(a):
    sys.path[:0] = [str(source() / 'tools/cohort')]
    from check_image import check as compare
    try:
        r = compare(a.lean.read_text(encoding='utf-8'), a.elf.read_bytes())
    except (OSError, AttributeError) as e:
        sys.exit(f'REFUSED: {a.lean} is not an imported image ({e})')
    if isinstance(r, str):
        sys.exit(f'REFUSED: {r}')
    print(f'{r} bytes agree')


def example(a):
    a.folder.mkdir(parents=True, exist_ok=True)
    d = source() / 'examples/functions'
    for x in ('elf/clamp_u32-armv7m.elf', 'contracts/clamp_u32.json', 'contracts/clamp_u32.lean'):
        shutil.copyfile(d / x, a.folder / ('clamp_u32' + pathlib.Path(x).suffix))
    print(f'{a.folder}: clamp_u32.elf, its signature (.json) and its contract (.lean)')


def prove(a):
    h = home()
    if not built(h):
        sys.exit('the Lean library is not built: run `cortexm2lean setup` once')
    environment(h)
    tool(h, 'tools.prove', a.rest)


def main():
    p = argparse.ArgumentParser(prog='cortexm2lean', description='Lean proofs about compiled Cortex-M code.')
    p.add_argument('--version', action='version', version=version())
    c = p.add_subparsers(dest='command', required=True)
    c.add_parser('setup', help='build the Lean library once').set_defaults(run=setup)
    c.add_parser('doctor', help='check Lean, Python packages and the library').set_defaults(run=doctor)
    s = c.add_parser('example', help='copy an example ELF with its contract to a folder')
    s.add_argument('folder', type=pathlib.Path)
    s.set_defaults(run=example)
    c.add_parser('prove', add_help=False, help='prove that the entry function of an ELF meets a contract (options: prove --help)').set_defaults(run=prove)
    for name, run, text in (('inspect', inspect, 'what the entry of an ELF can reach, as JSON'),
                            ('import', do_import, 'write the code that the entry can reach as a Lean value')):
        s = c.add_parser(name, help=text)
        s.add_argument('elf', type=pathlib.Path)
        s.add_argument('--profile', choices=PROFILES, required=True)
        if name == 'import':
            s.add_argument('--namespace', default='Proof.Image')
            s.add_argument('--signature', type=pathlib.Path, help='JSON file with the parameters and the result, as for prove')
            s.add_argument('-o', '--output', type=pathlib.Path, required=True)
        s.set_defaults(run=run)
    s = c.add_parser('check', help='compare an imported Lean image with an ELF, byte by byte')
    s.add_argument('lean', type=pathlib.Path)
    s.add_argument('elf', type=pathlib.Path)
    s.set_defaults(run=check)
    a, rest = p.parse_known_args()
    if rest and a.command != 'prove':
        p.error('unknown arguments: ' + ' '.join(rest))
    a.rest = rest
    a.run(a)


if __name__ == '__main__':
    main()

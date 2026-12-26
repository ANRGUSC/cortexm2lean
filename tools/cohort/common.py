"""Paths and frozen facts shared by the cohort tools. The cohort itself is read from outside this repository."""
import hashlib, json, os, pathlib, struct

ROOT = pathlib.Path(__file__).resolve().parents[2]
BENCH = ROOT / 'bench'
PROFILES = {'armv6m': 'thumbv6m-none-eabi', 'armv7m': 'thumbv7m-none-eabi'}
WIDTH = {'u8': 1, 'u16': 2, 'u32': 4, 'u64': 8, 'i8': 1, 'i16': 2, 'i32': 4, 'i64': 8, 'void': 0}

# Symbols that no input defines are linked to this address, outside every segment. The importer refuses an image
# whose reachable code refers to it, so a missing symbol matters only where the entry can get to it.
ABSENT = 0x08F00001


def cohort() -> pathlib.Path:
    """The frozen shared cohort (dev.json, contracts, kit, samples); set CC2LEAN_COHORT."""
    if 'CC2LEAN_COHORT' not in os.environ:
        raise SystemExit('set CC2LEAN_COHORT to the folder of the frozen cohort dev-v1')
    return pathlib.Path(os.environ['CC2LEAN_COHORT']).resolve()


def sources() -> pathlib.Path:
    return pathlib.Path(os.environ.get('CC2LEAN_SRC', cohort() / 'src')).resolve()


def work() -> pathlib.Path:
    d = pathlib.Path(os.environ.get('CORTEXM_WORK', ROOT / '.lake' / 'cohort'))
    d.mkdir(parents=True, exist_ok=True)
    return d


def side() -> str:
    """Which side of the cohort: the name of its list (`dev.json`) and of its folder in contracts/; set CC2LEAN_SIDE."""
    return os.environ.get('CC2LEAN_SIDE', 'dev')


def listing() -> dict:
    return json.loads((cohort() / f'{side()}.json').read_text())


def functions() -> list:
    return listing()['functions']


def contract_dir(fid: str) -> pathlib.Path:
    return cohort() / 'contracts' / side() / fid


def contract(fid: str) -> dict:
    return json.loads((contract_dir(fid) / 'contract.json').read_text())


def evidence() -> pathlib.Path:
    """Where results go; set CORTEXM_EVIDENCE to keep a run out of the repository. They hold numbers, hashes and causes, never contracts."""
    d = pathlib.Path(os.environ.get('CORTEXM_EVIDENCE', ROOT / 'evidence'))
    d.mkdir(parents=True, exist_ok=True)
    return d


def manifest() -> pathlib.Path:
    return BENCH / 'manifest.json' if side() == 'dev' else evidence() / f'manifest-{side()}.json'


def sha(data) -> str:
    if isinstance(data, pathlib.Path):
        data = data.read_bytes()
    return hashlib.sha256(data).hexdigest()


def samples(fid: str, params: list) -> list:
    """The frozen inputs: per sample, scalars (zero extended) and region bytes."""
    data, off, out = (cohort() / 'samples' / f'{fid}.bin').read_bytes(), 0, []
    ns = sum(p['kind'] != 'region' for p in params)
    nr = len(params) - ns
    while off < len(data):
        sc = list(struct.unpack_from(f'<{ns}Q', data, off)); off += 8 * ns
        rg = []
        for _ in range(nr):
            n, = struct.unpack_from('<I', data, off); off += 4
            rg.append(data[off:off + n]); off += n
        out.append((sc, rg))
    if off != len(data) or len(out) != 200:
        raise ValueError(f'{fid}: malformed sample file')
    return out


def profiles_dir() -> pathlib.Path:
    """The frozen instruction lists, vendored for the model's own tests."""
    return pathlib.Path(os.environ.get('CC2LEAN_PROFILES', ROOT / 'tests/machine/profiles'))

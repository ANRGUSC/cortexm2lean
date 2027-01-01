"""Which functions reach the trigger of the late run: who.py PROFILE ID... prints ids, labels, numbers only. Diagnosis, never evidence."""
import os, pathlib, re, sys, tempfile
ROOT = pathlib.Path(__file__).resolve().parents[1]; sys.path[:0] = [str(ROOT), str(ROOT / 'tools/cohort')]
from tools.prove import core
from common import contract, contract_dir
prof = sys.argv[1]; base = pathlib.Path(os.environ['ADHOC_IMAGES'])
for f in sys.argv[2:]:
    elf = next(p for p in (base / prof / f / 'image.elf', base / 'cortexm' / prof / f / 'image.elf', base / f / 'image.elf') if p.exists())
    out = pathlib.Path(tempfile.mkdtemp()); mod, con = f'C.{prof}.{f}', f'K.{prof}_{f}'
    log = out / 'log'; os.environ['CMLOG'] = str(log)
    try:
        _, before = core.prepare(out, elf, prof, contract(f), contract_dir(f) / 'Contract.lean', mod, con)
        row, _, _ = core.decide(out, mod, con, f'{f}.contract', before, data='  data := []\n' not in core.module_file(out, mod).read_text())
    except Exception as e:
        print(prof, f, type(e).__name__); continue
    g = log.read_text(errors='replace') if log.exists() else ''
    line = f"{prof} {f} {row['label']} {row['seconds']} s {row['peak_mb']} MB, path ends {len(re.findall(r' path [0-9]+ ends', g))}, late run asked at {re.findall(r'late run asked at path ([0-9]+)', g)}"
    print(line, flush=True)
    with open(pathlib.Path(os.environ['ADHOC_OUT']) / 'who.txt', 'a') as h: h.write(line + '\n')

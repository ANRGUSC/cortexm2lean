#!/usr/bin/env python3
"""Release notes on standard output: the newest section of CHANGELOG.md and the results table of README.md."""
import pathlib, re, sys, tomllib

ROOT = pathlib.Path(__file__).resolve().parents[1]
URL = 'https://github.com/ANRGUSC/cortexm2lean/blob/v'
version = tomllib.loads((ROOT / 'lakefile.toml').read_text())['version']
section = re.search(rf'^## {re.escape(version)}.*?\n(.*?)(?=^## |\Z)', (ROOT / 'CHANGELOG.md').read_text(), re.M | re.S)
results = re.search(r'<!-- results -->\n(.*?)<!-- end of results -->', (ROOT / 'README.md').read_text(), re.S)
if not section or not results:
    sys.exit('no section for this version, or no results')
text = f"""{section[1].strip()}

Results on the development set (the held-out set has not been run):

{results[1].strip()}

`SHA256SUMS` holds the checksums of the files. Install: [docs/install.md](docs/install.md)."""
print(re.sub(r'\]\((docs/[^)]*)\)', lambda m: f']({URL}{version}/{m[1]})', text))

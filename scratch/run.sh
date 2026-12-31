#!/bin/bash
# Own loops of the independent review of pull request 25. Scratch, not for merging.
D=scratch/cm25; C=$(command -v clang-18 || command -v clang); L=$(command -v ld.lld-18 || command -v ld.lld); W=$(mktemp -d)
# arguments: profile, group (0 or 1)
for p in $1; do for n in $(python3 -c "import json;print(*list(json.load(open('$D/names.json')))[$2::2])"); do
  f=$(python3 -c "import json;print(json.load(open('$D/names.json'))['$n'])")
  $C -Os -ffreestanding -fno-builtin -ffunction-sections --target=thumb${p#arm}-none-eabi -c $D/a.c -o $W/o && $L -static --gc-sections --build-id=none -T bench/image.ld -e $f -u $f $W/o -o $W/$n.elf || { echo "$n $p build failed" >> $ADHOC_OUT/rows.txt; continue; }
  s=120; case $n in *_ok) s=300;; esac
  python3 -m tools.prove --elf $W/$n.elf --profile $p --signature $D/$n.json --contract $D/$n.lean --name $n.contract --out $W/$n-$p --seconds $s > $W/log 2>&1
  python3 - "$n" "$p" "$W/log" "$W/$n-$p" >> $ADHOC_OUT/rows.txt <<'P'
import sys,json,re,pathlib
n,p,l,o=sys.argv[1:]; t=open(l).read(); r={}
for x in t.split('\n'):
    if x.startswith('{'): r=json.loads(x[:x.rindex('}')+1])
s=set()
for f in pathlib.Path(o).rglob('*.txt'): s|=set(re.findall(r'loops: \d+ summaries',f.read_text(errors='replace')))
s|=set(re.findall(r'loops: \d+ summaries',t))
print(n,p,r.get('label','NO ROW '+t[-200:]),r.get('cause',''),r.get('seconds'),r.get('peak_mb'),r.get('axioms',''),*s)
P
done; done
wc -l $ADHOC_OUT/rows.txt

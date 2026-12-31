#!/bin/bash
# Own loops of the independent review of pull request 27. Scratch, not for merging. Arguments: profile, group (0, 1 or 2)
D=scratch/cm27; C=$(command -v clang-18 || command -v clang); L=$(command -v ld.lld-18 || command -v ld.lld); W=$(mktemp -d)
row() { # name, elf, folder of the contract
  export CMLOG=$W/$1.cm
  s=150; case $1 in *_ok|up_word) s=240;; esac
  python3 -m tools.prove --elf $2 --profile $p --signature $3/$1.json --contract $3/$1.lean --name $1.contract --out $W/$1-$p --seconds $s > $W/log 2>&1
  python3 - "$1" "$p" "$W/log" "$W/$1-$p" "$CMLOG" >> $ADHOC_OUT/rows.txt <<'P'
import sys,json,re,pathlib,collections
n,p,l,o,c=sys.argv[1:]; t=open(l).read(); r={}
for x in t.split('\n'):
    if x.startswith('{'): r=json.loads(x[:x.rindex('}')+1])
s=set()
for f in pathlib.Path(o).rglob('*.txt'): s|=set(re.findall(r'loops: \d+ summaries',f.read_text(errors='replace')))
s|=set(re.findall(r'loops: \d+ summaries',t))
print(n,p,r.get('label','NO ROW '+t[-300:]),r.get('cause',''),r.get('seconds'),r.get('peak_mb'),r.get('claim',''),r.get('axioms',''),*s)
if pathlib.Path(c).exists():
    k=collections.Counter(re.sub(r'\s+',' ',x)[:420] for x in open(c,errors='replace') if x.startswith('loop '))
    for x,m in k.most_common(8): print('    ',m,x)
print('     end:',re.sub(r'\s+',' ',t)[:500] if r.get('label')!='unconditional' else 'proved')
P
}
p=$1; N=${3:-names}
for n in $(python3 -c "import json;print(*list(json.load(open('$D/$N.json')))[$2::3])"); do
  f=$(python3 -c "import json;print(json.load(open('$D/$N.json'))['$n'])")
  $C -Os -ffreestanding -fno-builtin -ffunction-sections --target=thumb${p#arm}-none-eabi -c $D/a.c -o $W/o && $L -static --gc-sections --build-id=none -T bench/image.ld -e $f -u $f $W/o -o $W/$n.elf || { echo "$n $p build failed" >> $ADHOC_OUT/rows.txt; continue; }
  row $n $W/$n.elf $D
done
if [ $2 = 2 ] && [ $N = names ]; then
  CLANG=$C LLD=$L python3 tests/fixtures/waits/waits.py $W/waits
  for n in up_word by_two two_stores moving_end; do row $n $W/waits/$n-$p.elf $W/waits; done
fi
cat $ADHOC_OUT/rows.txt | wc -l

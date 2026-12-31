#!/bin/bash
# Own functions of the independent review of pull request 28. Scratch, not for merging. Arguments: profile, seconds, names
D=scratch/cm28/ex; p=$1; s=$2; shift 2; W=$(mktemp -d)
for n in "$@"; do
  CMLOG=$W/$n.cm python3 -m tools.prove --elf $D/$n-$p.elf --profile $p --signature $D/$n.json --contract $D/$n.lean --name $n.contract --out $W/$n --seconds $s > $W/log 2>&1
  python3 - "$n" "$p" "$W/log" "$W/$n.cm" >> $ADHOC_OUT/rows.txt <<'P'
import sys,json,re,pathlib
n,p,l,c=sys.argv[1:]; t=open(l).read(); r={}
for x in t.split('\n'):
    if x.startswith('{'): r=json.loads(x[:x.rindex('}')+1])
print(n,p,r.get('label','NO ROW '+t[-300:]),'|',r.get('cause',''),'|',r.get('seconds'),r.get('peak_mb'),r.get('claim',''),r.get('axioms',''))
k=open(c,errors='replace').read() if pathlib.Path(c).exists() else ''
print('    blocks',len(re.findall('block: start',k)),'values',k.count('\n') and len(re.findall(r'value \d+ ',k)),'loopsum',k.count('with loop summaries'))
for x in re.findall(r'path end.*',k)[:4]: print('    ',x[:260])
for x in re.findall(r'.*false for.*|.*counterexample.*',k)[:3]: print('    ',x[:200])
if r.get('label')!='unconditional': print('     end:',re.sub(r'\s+',' ',t)[:500])
P
done
wc -l $ADHOC_OUT/rows.txt

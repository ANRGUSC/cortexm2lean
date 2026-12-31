#!/bin/bash
# Why a loop got a summary or not. For a function of the cohort only general reasons and numbers are written: no terms, goals or addresses.
export CORTEXM_WORK=$PWD/scratch-work CORTEXM_EVIDENCE=$PWD/scratch-work/evidence PROVE_PARALLEL=1
mkdir -p $CORTEXM_EVIDENCE; cp evidence/proofs-dev.json $CORTEXM_EVIDENCE/
for p in armv7m armv6m; do for f in "$@"; do
  mkdir -p $CORTEXM_WORK/$p; for d in "$ADHOC_IMAGES/$p" "$ADHOC_IMAGES/cortexm/$p" "$ADHOC_IMAGES"; do [ -d "$d/$f" ] && cp -r "$d/$f" $CORTEXM_WORK/$p/ && break; done
  rm -f log; CMLOG=$PWD/log python3 bench/prove.py $p/$f | grep "^$p $f" | cut -c1-120
  python3 - $p $f <<'P'
import re,sys,collections
heads={}; n=collections.Counter(); first={}; t0=None; steps=0
for l in open('log',errors='replace'):
    if (m:=re.match(r'(\d+) pc \d+ steps',l)): t0=t0 or int(m[1]); t=int(m[1]); steps+=1
    if (m:=re.match(r'loop (\d+): ([a-zA-Z ,]+)',l)): k=(heads.setdefault(m[1],len(heads)+1),m[2].strip()); n[k]+=1; first.setdefault(k,(t-t0)//1000 if t0 else 0)
    if l.startswith('with loop summaries'): k=(0,'second run starts'); n[k]+=1; first[k]=(t-t0)//1000; print('second run because:',re.sub(r'[^a-zA-Z ,].*','',l[28:]))
print(sys.argv[1],sys.argv[2],'steps',steps)
for k in n: print('  loop',k[0],k[1],'times',n[k],'first at second',first[k])
P
done; done

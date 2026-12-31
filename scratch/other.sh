#!/bin/bash
# Measurement only: when the second run starts and ends in one row, and when paths end. Numbers only. scratch/other.sh PROFILE ID...
p=$1; shift
export CORTEXM_WORK=$PWD/work CORTEXM_EVIDENCE=$PWD/ev PROVE_PARALLEL=1; mkdir -p $CORTEXM_WORK/$p $CORTEXM_EVIDENCE; cp evidence/proofs-dev.json $CORTEXM_EVIDENCE/
for f in "$@"; do for d in "$ADHOC_IMAGES/$p" "$ADHOC_IMAGES/cortexm/$p" "$ADHOC_IMAGES"; do [ -d "$d/$f" ] && cp -r "$d/$f" $CORTEXM_WORK/$p/ && break; done
rm -f log; CMLOG=$PWD/log python3 bench/prove.py $p/$f 2>/dev/null | grep "^$p $f" | cut -c1-120 | tee -a $ADHOC_OUT/s.txt
python3 - $f >> $ADHOC_OUT/s.txt <<'P'
import re,sys
t0=None; n=0
for l in open('log',errors='replace'):
    m=re.match(r'(\d{5,}) (pc|path (\d+) ends|the other run (starts|has a proof|fails))',l)
    if not m: continue
    t0=t0 or int(m[1])
    if m[2]!='pc': print(sys.argv[1], round((int(m[1])-t0)/1000,1), m[2])
P
done
exit 0

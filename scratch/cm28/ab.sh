#!/bin/bash
# Same machine, base and head in turn: ids, labels, seconds and peak MB only. Scratch, not for merging. Arguments: profile, rounds, ids
p=$1; r=$2; shift 2; B=fb724dcb7b87688c71bb679ea5160cb42caf03b9; H=$PWD; W=$(mktemp -d)
git cat-file -e $B 2>/dev/null || git fetch -q --depth 1 origin $B 2>/dev/null || git fetch -q --depth 1 https://github.com/ANRGUSC/cortexm2lean $B
git worktree add -q --detach $W/base $B || { echo "no base"; exit 1; }
cp -r .lake $W/base/.lake
(cd $W/base && lake build CortexM.Prove CC2Lean checkproof 2>&1 | tail -1)
grep -m1 'model name' /proc/cpuinfo
for k in $(seq $r); do for d in "$@"; do for s in base head; do
  t=$H; [ $s = base ] && t=$W/base
  (cd $t && CORTEXM_WORK=$ADHOC_IMAGES CORTEXM_EVIDENCE=$W/ev-$s PROVE_PARALLEL=1 python3 bench/prove.py $p/$d > $W/log 2>&1)
  python3 - $s $k $p $d $W/ev-$s/proofs-dev.json <<'P' | tee -a $ADHOC_OUT/ab.txt
import json,sys
s,k,p,d,f=sys.argv[1:]; x=json.load(open(f))['functions'][p][d]
print(s,k,p,d,x['label'],x.get('cause',''),'seconds',x['seconds'],'judge',x.get('check_seconds'),'peak',x['peak_mb'],'prover',x.get('prover_sha256','')[:8])
P
done; done; done

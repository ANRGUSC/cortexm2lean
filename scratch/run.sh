#!/bin/bash
# Measurement only: where one row spends its time, for variants of the prover on one runner. scratch/run.sh PROFILE ID VARIANT...
p=$1; f=$2; shift 2; R=$PWD
grep -m1 "model name" /proc/cpuinfo | tee -a "$ADHOC_OUT/summary.txt"
for v in "$@"; do
  w=$(mktemp -d)/t; mkdir -p $w; cp -r $R/. $w/; cd $w
  [ $v != base ] && git apply --check scratch/step.patch 2>/dev/null && git apply scratch/step.patch
  python3 scratch/prof.py $v | tee -a "$ADHOC_OUT/summary.txt"
  lake build CortexM.Prove CC2Lean checkproof > "$ADHOC_OUT/build-$v.txt" 2>&1; echo "$v build exit $?" | tee -a "$ADHOC_OUT/summary.txt"
  export CORTEXM_WORK=$w/work CORTEXM_EVIDENCE=$w/ev PROVE_PARALLEL=1; mkdir -p $CORTEXM_WORK/$p $CORTEXM_EVIDENCE; cp evidence/proofs-dev.json $CORTEXM_EVIDENCE/
  for d in "$ADHOC_IMAGES/$p" "$ADHOC_IMAGES/cortexm/$p" "$ADHOC_IMAGES"; do [ -d "$d/$f" ] && cp -r "$d/$f" $CORTEXM_WORK/$p/ && break; done
  CMPROF=$w/events python3 bench/prove.py $p/$f 2>/dev/null | grep "^$p $f" | cut -c1-120 | sed "s/^/$v /" | tee -a "$ADHOC_OUT/summary.txt"
  python3 scratch/prof2.py $w/events $v >> "$ADHOC_OUT/summary.txt" 2>&1
  for o in $(find $CORTEXM_WORK/proofs -name "*_meets*.out"); do echo "$v $(basename $o)"; grep -aE "^	[a-zA-Z .:]+ [0-9.]+m?s$" $o; done >> "$ADHOC_OUT/summary.txt"
  cd $R
done
exit 0

#!/bin/bash
# Measurement only, not for merging: numbers about one row (steps, splits, kinds of goals, memory over time). scratch/diag.sh PROFILE ID...
p=$1; shift; R=$PWD
grep -m1 "model name" /proc/cpuinfo | tee -a "$ADHOC_OUT/summary.txt"
for f in "$@"; do
  export CORTEXM_WORK=$(mktemp -d) CORTEXM_EVIDENCE=$(mktemp -d) PROVE_PARALLEL=1; mkdir -p $CORTEXM_WORK/$p; cp evidence/proofs-dev.json $CORTEXM_EVIDENCE/
  for d in "$ADHOC_IMAGES/$p" "$ADHOC_IMAGES/cortexm/$p" "$ADHOC_IMAGES"; do [ -d "$d/$f" ] && cp -r "$d/$f" $CORTEXM_WORK/$p/ && break; done
  export CMLOG=$CORTEXM_WORK/log
  python3 scratch/diag.py $p/$f "$ADHOC_OUT/$f.txt"
done
lake env lean scratch/ax.lean > "$ADHOC_OUT/axioms.txt" 2>&1
exit 0

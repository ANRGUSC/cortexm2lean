#!/bin/bash
# Measurement only: the same rows at several commits in turn on one runner. scratch/trio.sh ROUNDS PROFILE/ID,PROFILE/ID COMMIT...
k=$1; xs=$2; shift 2; w=$(mktemp -d); S=$PWD/scratch; grep -m1 "model name" /proc/cpuinfo >> $ADHOC_OUT/pair.txt
git fetch -q origin "$@" || git fetch -q origin
for c in "$@"; do git worktree add -q --detach $w/$c $c && cp -r .lake $w/$c/; (cd $w/$c && lake build CortexM.Prove CC2Lean checkproof > /dev/null 2>&1; echo "build $c exit $?" >> $ADHOC_OUT/pair.txt); done
export PROVE_PARALLEL=1
for r in $(seq $k); do for x in ${xs//,/ }; do for c in "$@"; do p=${x%/*}; f=${x#*/}
  export CORTEXM_WORK=$w/$c/work CORTEXM_EVIDENCE=$w/$c/ev; mkdir -p $CORTEXM_WORK/$p $CORTEXM_EVIDENCE; cp $w/$c/evidence/proofs-dev.json $CORTEXM_EVIDENCE/
  for d in "$ADHOC_IMAGES/$p" "$ADHOC_IMAGES/cortexm/$p" "$ADHOC_IMAGES"; do [ -d "$d/$f" ] && cp -r "$d/$f" $CORTEXM_WORK/$p/ && break; done
  rm -f $w/log; (cd $w/$c && CMLOG=$w/log python3 bench/prove.py $x 2>/dev/null | grep "^$p $f" | cut -c1-120 | sed "s/^/${c:0:7} round $r /" >> $ADHOC_OUT/pair.txt)
  python3 $S/marks.py $w/log >> $ADHOC_OUT/pair.txt
done; done; done
exit 0

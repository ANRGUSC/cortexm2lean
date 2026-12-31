#!/bin/bash
# Review of pull request 24, not for merging: one cohort row at two commits in turn on the same runner. scratch/pair.sh PROFILE/ID BASE HEAD ROUNDS
id=$1; b=$2; h=$3; k=$4; w=$(mktemp -d)
git fetch -q --depth 1 origin $b $h || git fetch -q origin
for c in $b $h; do git worktree add -q --detach $w/$c $c && cp -r .lake $w/$c/ 2>/dev/null; (cd $w/$c && lake build CortexM.Prove CC2Lean checkproof > /dev/null 2>&1; echo "build $c exit $?" | tee -a $ADHOC_OUT/pair.txt); done
for r in $(seq $k); do for c in $b $h; do
  (cd $w/$c && CORTEXM_EVIDENCE=$w/ev-$c-$r PROVE_PARALLEL=1 python3 bench/prove.py $id 2>/dev/null | grep -E "unconditional|inconclusive" | grep -v "{" | sed "s/^/$c round $r /" | tee -a $ADHOC_OUT/pair.txt)
done; done
exit 0

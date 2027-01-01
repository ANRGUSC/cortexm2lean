#!/bin/bash
# The same rows at the base and at the head on one runner, in turn: pair.sh BASE PROFILE ID..  Ids, labels and numbers only.
B=$1; P=$2; shift 2
git fetch -q --depth 1 origin "$B" || { echo "error: no base"; exit 1; }
git worktree add -q /tmp/base "$B" && cp -r .lake /tmp/base/ && (cd /tmp/base && lake build CortexM.Prove CC2Lean checkproof > /tmp/b.txt 2>&1) || { echo "error: base build"; exit 1; }
H=$PWD; grep -m1 "model name" /proc/cpuinfo > "$ADHOC_OUT/pairs.txt"
for k in 1 2; do for w in base head; do for i in "$@"; do
  cd $([ $w = base ] && echo /tmp/base || echo "$H")
  CORTEXM_EVIDENCE=/tmp/ev-$w python3 bench/prove.py "$P/$i" 2>&1 | grep -oE "^armv.m D[0-9]+ .*" | cut -c1-110 | sed "s/^/$w $k /" >> "$ADHOC_OUT/pairs.txt"
done; done; done

#!/bin/bash
# build, then each example given as NAME:PROFILE (key lines only, not the whole trace), and cohort rows given as D45:PROFILE (counts only)
lake build CortexM.Prove CC2Lean checkproof > /tmp/b.txt 2>&1; rc=$?
grep -v "^✔\|^ℹ\|linter\|^$" /tmp/b.txt | head -c 60000 > "$ADHOC_OUT/build.txt"
[ $rc = 0 ] || exit 1
S=$1; shift
for x in "$@"; do n=${x%:*}; p=${x#*:}
  case $n in D*) bash scratch/diag.sh $p $n ;; *) bash scratch/peek.sh $n $p scratch/prove.tac $S; rm -f "$ADHOC_OUT/$n-$p.trace.txt" ;; esac
done

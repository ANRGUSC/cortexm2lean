#!/bin/bash
# Measurement only, not for merging. scratch/try.sh DIR NAME...   DIR: ex (the review's controls) or own (examples/functions)
lake build CortexM.Prove CC2Lean checkproof > "$ADHOC_OUT/build.txt" 2>&1; rc=$?
echo "build exit $rc"
[ $rc = 0 ] || exit 1
d=$1; shift
for n in "$@"; do for p in ${PROFILES:-armv6m armv7m}; do
  if [ $d = ex ]; then e=scratch/ex/$n-$p.elf; c=scratch/ex/$n; else e=examples/functions/elf/$n-$p.elf; c=examples/functions/contracts/$n; fi
  [ -f $e ] || continue
  out=$(mktemp -d); s=$(date +%s); export CMLOG=$out/log.txt; touch $CMLOG
  timeout 420 python3 -m tools.prove --elf $e --profile $p --signature $c.json --contract $c.lean --name $n.contract --out $out > $out/res.txt 2>&1; rc=$?
  t=$(date +%s)
  echo "$n $p exit $rc seconds $((t - s)) paths $(grep -c 'path .* ends' $CMLOG)"
  { echo "$n $p exit $rc seconds $((t - s))"; grep -hE "^call|other run|with loop|path (1|16|17|32|64) ends" $CMLOG | cut -c1-300 | head -60; tail -1 $CMLOG | cut -c1-200; tail -c 1500 $out/res.txt | iconv -c -f utf-8 -t utf-8; echo; echo ----; } >> "$ADHOC_OUT/all.txt"
done; done
exit 0

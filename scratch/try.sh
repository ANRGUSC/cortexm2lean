#!/bin/bash
# Review of pull request 24, not for merging: prove the review's own functions with the tool's driver. scratch/try.sh NAME...
for n in "$@"; do for p in ${PROFILES:-armv6m armv7m}; do
  out=$(mktemp -d); s=$(date +%s); export CMLOG=$out/log.txt; : > $CMLOG
  timeout 420 python3 -m tools.prove --elf scratch/ex/$n-$p.elf --profile $p --signature scratch/ex/$n.json \
    --contract scratch/ex/$n.lean --name $n.contract --out $out > $out/res.txt 2>&1; rc=$?
  e=$(date +%s)
  { echo "$n $p exit $rc seconds $((e - s))"; grep -h "^call\|other\|second run" $CMLOG | sort | uniq -c | head -12; tail -c 2500 $out/res.txt | iconv -c -f utf-8 -t utf-8; echo; echo ----; } | tee -a "$ADHOC_OUT/all.txt"
done; done
exit 0

#!/bin/bash
# Delta review, not for merging: lines of the second run after its end. Only that run joins calls, so a joined call after its end is its left-over thread.
for n in "$@"; do out=$(mktemp -d); export CMLOG=$out/log.txt; : > $CMLOG
  python3 -m tools.prove --elf scratch/ex/$n-armv6m.elf --profile armv6m --signature scratch/ex/$n.json --contract scratch/ex/$n.lean --name $n.contract --out $out > $out/res.txt 2>&1; rc=$?
  { echo "$n exit $rc"; grep -nE "the other run|^call joined|^call not" $CMLOG | cut -c1-110; awk '/^[0-9]+ (pc|path|the)/{l=$1} END{print "last time", l}' $CMLOG
    awk '/the other run fails/{f=1;t=$1} f&&/^call joined/{n++} END{print "calls joined after the end:", n+0, "end", t}' $CMLOG; grep -oE '"(label|cause|seconds)": [^,]*' $out/res.txt; } | iconv -c -f utf-8 -t utf-8 | tee -a "$ADHOC_OUT/orphan.txt"
done; exit 0

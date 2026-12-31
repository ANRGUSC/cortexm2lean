#!/bin/bash
# Measurement only: prove one own example with the prover's log and return the part about calls.  scratch/m6log.sh NAME PROFILE SECONDS
n=$1; p=$2; out=$(mktemp -d)
CMLOG=$out/cm.log python3 -m tools.prove --elf examples/functions/elf/$n-$p.elf --profile $p --signature examples/functions/contracts/$n.json \
  --contract examples/functions/contracts/$n.lean --name $n.contract --out $out --seconds ${3:-60} > $out/res.txt 2>&1
echo "example $n profile $p exit $?"
grep -a -n "^call\|call " $out/cm.log | head -40 > "$ADHOC_OUT/calls.txt"
grep -a -A60 "^call: " $out/cm.log | head -c 200000 > "$ADHOC_OUT/call-detail.txt"
grep -a "^diag" $out/res.txt | head -40 > "$ADHOC_OUT/diag.txt"
exit 0

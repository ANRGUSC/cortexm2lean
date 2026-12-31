#!/bin/bash
# Measurement only: prove example functions with the tool's own driver, one plain line each.  scratch/m6x.sh NAME... [-- SECONDS]
for n in "$@"; do for p in ${PROFILES:-armv6m armv7m}; do
  out=$(mktemp -d); s=$(date +%s)
  python3 -m tools.prove --elf examples/functions/elf/$n-$p.elf --profile $p --signature examples/functions/contracts/$n.json \
    --contract examples/functions/contracts/$n.lean --name $n.contract --out $out > $out/res.txt 2>&1; rc=$?
  e=$(date +%s)
  echo "example $n profile $p exit $rc seconds $((e - s))"
  tail -c 1500 $out/res.txt > "$ADHOC_OUT/$n-$p.txt"
  grep -a "^diag call\|^diag reason" $out/res.txt | head -60 > "$ADHOC_OUT/$n-$p-calls.txt"
done; done
exit 0

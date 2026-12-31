#!/bin/bash
# Reviewer's attacks on pull request 23, ARMv6-M. NOT FOR MERGING. run.sh CONTRACT...
R=scratch/rcm23
for c in "$@"; do
  s=$(date +%s)
  python3 -m tools.prove --elf $R/elf/${c%%_*}.elf --profile armv6m --signature $R/c/$c.json --contract $R/c/$c.lean --name $c.contract --out /tmp/out-$c > "$ADHOC_OUT/$c.txt" 2>&1
  rc=$?
  cp /tmp/out-$c/messages.txt "$ADHOC_OUT/$c-messages.txt" 2>/dev/null
  echo "skips $c $(grep -c "readByte skip" "$ADHOC_OUT/$c.txt" /tmp/out-$c/messages.txt 2>/dev/null | tr "\n" " ")"
  echo "RESULT $c exit $rc seconds $(( $(date +%s) - s ))"
done

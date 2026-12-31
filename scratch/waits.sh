#!/bin/bash
# own functions only (tests/fixtures/waits)
W=$PWD/scratch-waits; python3 tests/fixtures/waits/waits.py $W
for n in up_word by_two two_stores moving_end; do for p in armv7m armv6m; do
  CMLOG=$PWD/log python3 -m tools.prove --seconds 150 --elf $W/$n-$p.elf --profile $p --signature $W/$n.json --contract $W/$n.lean --name $n.contract --out $W/out-$n-$p | tail -1 | python3 -c "
import sys,json
l=sys.stdin.read(); d=json.loads(l[:l.rindex('}')+1]); print('$n','$p',d['label'],d.get('cause','-'),d['seconds'])" | tee -a "$ADHOC_OUT/waits.txt"
  grep -h '^loop' log | cut -c1-300 | sort | uniq -c >> "$ADHOC_OUT/waits.txt"; rm -f log
done; done
python3 examples/functions/run.py count_to | cut -c1-200 | tee -a "$ADHOC_OUT/waits.txt"

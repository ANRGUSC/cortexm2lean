#!/bin/bash
# The clean functions through the normal tool: label, seconds, and which run proved. Measurement only. run.sh NAME...
grep -m1 "model name" /proc/cpuinfo | tee -a "$ADHOC_OUT/all.txt"; python3 scratch/all/all.py /tmp/l
for n in "$@"; do for p in armv6m armv7m; do
  python3 -m tools.prove --elf /tmp/l/$n-$p.elf --profile $p --signature /tmp/l/$n.json --contract /tmp/l/$n.lean --name $n.contract --out /tmp/o/$n-$p > /tmp/o.txt 2>&1
  python3 -c "
import json,re; t=open('/tmp/o.txt').read(); l=t.strip().split('\n')[-1]
try: r=json.loads(l[:l.rindex('}')+1]); s=(r['label'],r.get('claim'),r['seconds'],r['peak_mb'],r.get('cause',''))
except Exception: s=('ERROR',t[-300:])
print('$n $p',*s,re.findall(r'proved by [a-z ]+',t)[-1:],re.findall(r'loops: (\d+) summaries',t)[-1:])" | tee -a "$ADHOC_OUT/all.txt"
done; done; exit 0

#!/bin/bash
# Own examples with the rules of the late run on and off. Measurement only, never for merging. run.sh VARIANT:NAME,NAME ...   VARIANT: base, late, or a rule that is off
grep -m1 "model name" /proc/cpuinfo; python3 scratch/late/late.py /tmp/l
for a in "$@"; do v=${a%%:*}; for n in $(echo ${a#*:} | tr , ' '); do for p in armv6m armv7m; do
  unset CMLATE CMOFF; [ $v = base ] || export CMLATE=1; [ $v = base ] || [ $v = late ] || export CMOFF=$v
  python3 -m tools.prove --elf /tmp/l/$n-$p.elf --profile $p --signature /tmp/l/$n.json --contract /tmp/l/$n.lean --name $n.contract --out /tmp/o/$v-$n-$p --seconds ${SECS:-150} > /tmp/o.txt 2>&1
  python3 -c "
import json,re; t=open('/tmp/o.txt').read(); l=t.strip().split('\n')[-1]
try: r=json.loads(l[:l.rindex('}')+1]); s=(r['label'],r.get('claim'),r['seconds'],r['peak_mb'],r.get('cause',''))
except Exception: s=('ERROR',t[-500:])
m=re.findall(r'loops: (\d+ summaries, \d+ trial)',t); print('$v $n $p',*s,m[-1:])" | tee -a "$ADHOC_OUT/late.txt"
done; done; done; exit 0

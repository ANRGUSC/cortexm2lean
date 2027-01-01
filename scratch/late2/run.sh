#!/bin/bash
# Own examples in the tool's own flow, with a rule or the whole late run off. Measurement only, never for merging. run.sh OFF:NAME,NAME ...   OFF: none, late, wire, drop
grep -m1 "model name" /proc/cpuinfo; python3 scratch/late2/late.py /tmp/l
for a in "$@"; do v=${a%%:*}; for n in $(echo ${a#*:} | tr , ' '); do for p in ${PROFILES:-armv6m armv7m}; do
  export CMOFF=$v CMLOG=/tmp/log.txt; rm -f /tmp/log.txt
  python3 -m tools.prove --elf /tmp/l/$n-$p.elf --profile $p --signature /tmp/l/$n.json --contract /tmp/l/$n.lean --name $n.contract --out /tmp/o/$v-$n-$p > /tmp/o.txt 2>&1
  python3 -c "
import json,re,os; t=open('/tmp/o.txt').read(); l=t.strip().split('\n')[-1]; g=open('/tmp/log.txt',errors='replace').read() if os.path.exists('/tmp/log.txt') else ''
try: r=json.loads(l[:l.rindex('}')+1]); s=(r['label'],r.get('claim'),r['seconds'],r['peak_mb'],r.get('cause',''))
except Exception: s=('ERROR',t[-500:])
m=re.findall(r'loops: (\d+ summaries, \d+ trial)',t); e=re.findall(r'the other run (?:starts|has a proof|fails)[^\n]{0,90}',g)
print('off=$v $n $p',*s,m[-1:],'ends',len(re.findall(r' path \d+ ends',g)),e)" | tee -a "$ADHOC_OUT/late.txt"
done; done; done; exit 0

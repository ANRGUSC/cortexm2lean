#!/bin/bash
# Where a cohort row spends its time: counts and seconds only. scratch/diag.sh PROFILE ID
rm -f /tmp/t; [ -n "$OLD" ] || sed -i "s/tactic='prove_contract'/tactic='prove_contract_rounds'/" tools/prove/core.py; CMLOG=/tmp/t CMSTAT=1 python3 bench/prove.py $1/$2 > /tmp/o 2>&1
python3 - <<'Y' | tee "$ADHOC_OUT/$1-$2.txt"
import re,collections
L=open('/tmp/t').read().split('\n')
t0=None; pcs=collections.Counter(); lens=[]; last=None; big=[]; ends=0; ev=[]
prev=None
for l in L:
    m=re.match(r'^(\d+) pc (\d+) steps (\d+)',l)
    if m:
        t=int(m[1]); t0=t0 or t; pcs[int(m[2])]+=1
        if prev and t-prev[0]>3000: big.append((round((prev[0]-t0)/1000,1),hex(prev[1]),t-prev[0]))
        prev=(t,int(m[2]))
    m=re.match(r'^(\d+) (path|value|the other|filled|condition)',l)
    if m and t0: ev.append((round((int(m[1])-t0)/1000,1),m[2]))
    m=re.match(r'^(round: proved in \d+ ms|round: OPEN in \d+ ms|premise in .*|condition: .*|named|goal by rounds|at the end|open|\d+ matched the goal in \d+ ms)',l)
    if m: ev.append((prev and round((prev[0]-t0)/1000,1),re.sub(r'^\d+ ','',m[1])))
    if l.startswith('path end'): ev.append(('-','path end failed'))
    if 'with loop summaries' in l: ev.append(('-','summaries'))
    m=re.match(r'^omega (\d+) ms',l)
    if m and int(m[1])>3000: ev.append(('-','omega %s ms'%m[1]))
import json
t=open('/tmp/o').read(); print('label',re.findall(r'"label": "[^"]*"',t)[-1:],re.findall(r'"cause": "[^"]*"',t)[-1:],re.findall(r'"seconds": [0-9.]+',t)[-1:],re.findall(r'"peak_mb": \d+',t)[-1:])
print('steps',sum(pcs.values()),'last step at',prev and round((prev[0]-t0)/1000,1),hex(prev[1]))
print('visits of the most visited',[(hex(a),n) for a,n in pcs.most_common(3)])
print('slow steps (start s, pc, ms)',big[:40])
c=[]
for e in ev:
    if c and c[-1][1]==e[1]: c[-1][2]+=1
    else: c.append([e[0],e[1],1])
for e in c[:250]: print('event',*e)
Y

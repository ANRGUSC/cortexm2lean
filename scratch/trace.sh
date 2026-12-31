#!/bin/bash
# Why a loop got a summary or not. For a function of the cohort only general reasons and numbers are written: no terms, goals or addresses.
export CORTEXM_WORK=$PWD/scratch-work CORTEXM_EVIDENCE=$PWD/scratch-work/evidence PROVE_PARALLEL=1
mkdir -p $CORTEXM_EVIDENCE; cp evidence/proofs-dev.json $CORTEXM_EVIDENCE/
for p in armv7m armv6m; do for f in "$@"; do
  mkdir -p $CORTEXM_WORK/$p; for d in "$ADHOC_IMAGES/$p" "$ADHOC_IMAGES/cortexm/$p" "$ADHOC_IMAGES"; do [ -d "$d/$f" ] && cp -r "$d/$f" $CORTEXM_WORK/$p/ && break; done
  rm -f log mem; ( while :; do for q in /proc/[0-9]*; do c=$(tr '\0' ' ' < $q/cmdline 2>/dev/null); case "$c" in *bin/lean*_meets*) echo "$(cut -d. -f1 /proc/uptime) $(basename "${c##* }" | cut -c1-40) $(grep VmRSS $q/status 2>/dev/null | tr -dc 0-9)" >> mem;; esac; done; sleep 3; done ) & M=$!
  CMLOG=$PWD/log python3 bench/prove.py $p/$f | grep "^$p $f" | cut -c1-120
  kill $M; awk '{print $2, $1, int($3/1024)}' mem | awk '!s[$1]{s[$1]=$2} {print "  mem", ($1 ~ /any/ ? "any" : "start"), $2-s[$1], $3}' > "$ADHOC_OUT/mem-$p.txt"
  python3 - $p $f >> "$ADHOC_OUT/summary.txt" <<'P'
import re,sys,collections
heads={}; n=collections.Counter(); first={}; t0=None; steps=0
for l in open('log',errors='replace'):
    if (m:=re.match(r'(\d+) pc \d+ steps',l)): t0=t0 or int(m[1]); t=int(m[1]); steps+=1
    if (m:=re.match(r'loop (\d+): ([a-zA-Z ,]+(?:: [a-zA-Z ,]+)?)',l)): k=(heads.setdefault(m[1],len(heads)+1),m[2].strip()); n[k]+=1; first.setdefault(k,(t-t0)//1000 if t0 else 0)
    if l.startswith('with loop summaries'): k=(0,'second run starts'); n[k]+=1; first[k]=(t-t0)//1000; print('second run because:',re.sub(r'[^a-zA-Z ,].*','',l[28:]))
print(sys.argv[1],sys.argv[2],'steps',steps)
# where the time goes: gaps between two timed lines, by what stands between them, in each run
run=1; last=None; seen=collections.Counter(); gaps=collections.defaultdict(lambda: [0,0]); ret=collections.Counter(); st=collections.Counter(); kinds=set()
for l in open('log',errors='replace'):
    if l.startswith('with loop summaries'): run+=1
    m=re.match(r'(\d+) (pc (\d+)|value (\d+))',l)
    if m:
        t=int(m[1])
        if last is not None:
            key=(run,'+'.join(sorted(kinds)) or ('value' if m[2].startswith('value') else 'step')); g=gaps[key]; g[0]+=t-last; g[1]+=1
        last=t; kinds=set(); st[run]+=m[2].startswith('pc'); ret[run]+=m[2]=='pc 0'
    else:
        k=re.match(r'(tt|omega|plan|loop|open|split|fnf)',l)
        if k: kinds.add(k[1])
for r in sorted(st): print('  run',r,'steps',st[r],'returns',ret[r])
for k,g in sorted(gaps.items(),key=lambda x:-x[1][0])[:14]: print('  run',k[0],'kind',k[1],'seconds',round(g[0]/1000,1),'times',g[1])
for k in n: print('  loop',k[0],k[1],'times',n[k],'first at second',first[k])
P
done; done

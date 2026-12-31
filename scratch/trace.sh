#!/bin/bash
# Why a loop got a summary or not. For a function of the cohort only general reasons and numbers are written: no terms, goals or addresses.
export CORTEXM_WORK=$PWD/scratch-work CORTEXM_EVIDENCE=$PWD/scratch-work/evidence PROVE_PARALLEL=1
mkdir -p $CORTEXM_EVIDENCE; cp evidence/proofs-dev.json $CORTEXM_EVIDENCE/
for p in armv7m armv6m; do for f in "$@"; do
  mkdir -p $CORTEXM_WORK/$p; for d in "$ADHOC_IMAGES/$p" "$ADHOC_IMAGES/cortexm/$p" "$ADHOC_IMAGES"; do [ -d "$d/$f" ] && cp -r "$d/$f" $CORTEXM_WORK/$p/ && break; done
  rm -f log mem
  python3 - <<'S' &
import os,time
t0=time.time()
while time.time()-t0<700:
    for q in os.listdir('/proc'):
        if q.isdigit():
            try: c=open(f'/proc/{q}/cmdline').read().split('\0')
            except OSError: continue
            if c[0].endswith('lean') and any('_meets' in x for x in c):
                try: r=[l for l in open(f'/proc/{q}/status') if l.startswith('VmRSS')]
                except OSError: continue
                if r: open('mem','a').write(f"{'any' if any('_meets_any' in x for x in c) else 'start'} {time.monotonic()*1000:.0f} {int(r[0].split()[1])//1024}\n")
    time.sleep(2)
S
  M=$!
  CMLOG=$PWD/log python3 bench/prove.py $p/$f | grep "^$p $f" | cut -c1-120
  kill $M; cp mem "$ADHOC_OUT/mem-$p.txt"
  python3 - $p $f >> "$ADHOC_OUT/summary.txt" <<'P'
import re,sys,collections
# the largest truth tables, and the longest pauses with what came before and after (kinds and numbers only)
L=[l.rstrip() for l in open('log',errors='replace')]
for k,l in enumerate(L):
    if l.startswith('goal kernel') and not any(x.startswith('goal done') for x in L[k+1:k+3]): print('  unfinished:',*(m.groups() if (m:=re.match(r'goal kernel \d+ sides ([\w ]+) size (\d+)',l)) else ('goal',)))
bits=collections.Counter()
for l in L:
    if (m:=re.match(r'tt: bits (\d+), nodes (\d+), facts (\d+)',l)): bits[int(m[1])]+=1
print(sys.argv[1:],'tables by input bits',sorted(bits.items()))
def kind(l):
    m=re.match(r'(tt: bits \d+, nodes \d+, facts \d+|tt: [a-z ]+|omega \d+ ms|\d+ value \d+|\d+ pc \d+ steps \d+|loop|plan|open|with loop|close \w+ \d+|goal kernel \d+ sides [\w() ]+ size \d+ uses \[[^\]]*\]?|goal done \d ms \d+|iso [a-z]+ \d+(?: type \d+ \d+| uses #\[[0-9, ]*\])?|fnf)',l); return re.sub(r'pc \d+ steps \d+','pc steps',m[1]) if m else None
T=[(int(m[1]),k) for k,l in enumerate(L) if (m:=re.match(r'(\d{5,}) (pc|value)',l))]
for (a,i),(b,j) in sorted(zip(T,T[1:]),key=lambda x:x[0][0]-x[1][0])[:6]:
    print('  pause ms',b-a,'at',a,':',' | '.join(x for x in map(kind,L[i:j+1]) if x)[:500])
# only names of lemmas and numbers: never a raw line of the log
done={}
for l in L:
    if (m:=re.match(r'piecedone (\d+-\d+) ok (\d) ms (\d+)$',l)): done[m[1]]=(m[2],int(m[3]))
shown=0
for l in L:
    m=re.match(r'piece (\d+-(\d+)) ([A-Za-z0-9_.\']+) args \[([A-Za-z0-9_.\', ]*)\]$',l)
    if m and (m[1] not in done or done[m[1]][1]>200) and shown<12:
        shown+=1; print('  PIECE nodes',m[2],m[3],'args',m[4][:300],'result',done.get(m[1],'NOT FINISHED'))
for l in L:
    if (m:=re.match(r'goal done \d ms (\d+)',l)) and int(m[1])>300: print('  heavy goal ms',m[1])
print('  end:',' | '.join(x for x in map(kind,L[-60:]) if x and 'pc steps' not in x)[-900:])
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
        if sum(st.values())%150==0 and m[2].startswith('pc'): print('  mark ms',t,'run',run,'steps',st[run],'returns',ret[run])
    else:
        k=re.match(r'(tt|omega|plan|loop|open|split|fnf)',l)
        if k: kinds.add(k[1])
for r in sorted(st): print('  run',r,'steps',st[r],'returns',ret[r])
for k,g in sorted(gaps.items(),key=lambda x:-x[1][0])[:14]: print('  run',k[0],'kind',k[1],'seconds',round(g[0]/1000,1),'times',g[1])
for k in n: print('  loop',k[0],k[1],'times',n[k],'first at second',first[k])
P
done; done

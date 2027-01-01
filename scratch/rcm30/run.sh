#!/bin/bash
# Review functions, same machine: run.sh PROFILE base,head NAME,NAME...   Scratch, not for merging.
p=$1; sides=${2//,/ }; names=${3//,/ }; B=631d056f50625b170d54b410847ba71bc4bd3676; H=$PWD; W=$(mktemp -d)
if [[ $sides == *base* ]]; then
  git cat-file -e $B 2>/dev/null || git fetch -q --depth 1 https://github.com/ANRGUSC/cortexm2lean $B
  git worktree add -q --detach $W/base $B || { echo "no base"; exit 1; }
  cp -r .lake $W/base/.lake
  (cd $W/base && lake build CortexM.Prove CC2Lean checkproof 2>&1 | tail -1)
fi
grep -m1 'model name' /proc/cpuinfo | tee -a $ADHOC_OUT/rows.txt
one() { s=$1; n=$2; t=$H; [ $s = base ] && t=$W/base
  (cd $t && CMLOG=$W/$s-$n.trace python3 -m tools.prove --elf $H/scratch/rcm30/ex/$n-$p.elf --profile $p --signature $H/scratch/rcm30/ex/$n.json --contract $H/scratch/rcm30/ex/$n.lean --name $n.contract --out $W/$s-$n > $W/$s-$n.txt 2>&1)
  python3 - $s $n $p $W/$s-$n.txt <<'P' | tee -a $ADHOC_OUT/rows.txt
import json,sys
s,n,p,f=sys.argv[1:]; t=open(f).read().strip().split('\n')[-1]
try:
    r=json.loads(t[:t.rindex('}')+1]); print(s,p,n,r['label'],'seconds',r.get('seconds'),'peak',r.get('peak_mb'),'cause',r.get('cause'),'axioms',','.join(r.get('axioms') or []))
except Exception: print(s,p,n,'no row',t[-300:])
P
  grep -hE 'path end|runs:|cut: (no|one|the)|bounds: (numbers|runs|false)|block rule|stride ' $W/$s-$n.trace 2>/dev/null | cut -c1-220 | sort | uniq -c | head -14 | sed "s/^/$s $n /" >> $ADHOC_OUT/trace.txt
}
export -f one; export H W p ADHOC_OUT
for n in $names; do for s in $sides; do echo $s $n; done; done | xargs -P 2 -L 1 bash -c 'one $0 $1'

#!/bin/bash
# One cohort row with two provers in turn on the same machine: scratch/pair.sh PROFILE ID BASE ; seconds and labels only
P=$1; I=$2; B=$3; H=$(git rev-parse HEAD)
git fetch -q origin "$B" || exit 1
say(){ python3 bench/prove.py $P/$I > /tmp/o 2>&1; python3 - "$1" /tmp/o <<'Y'
import sys,json,re
t=open(sys.argv[2]).read(); m=re.findall(r'\{.*"seconds".*?\}',t)
g=lambda k:(re.findall(r'"%s": ("[^"]*"|[0-9.]+)'%k,t) or ['none'])[-1].strip('"')
print(sys.argv[1],'label',g('label'),'seconds',g('seconds'),'peak',g('peak_mb'),'cause',g('cause'))
Y
}
use(){ git checkout -q "$1" -- CortexM && lake build > /tmp/b1 2>&1 && lake build CortexM.Prove CC2Lean checkproof > /tmp/b2 2>&1 || { echo "build failed"; exit 1; }; }
{ grep -m1 "model name" /proc/cpuinfo
for r in 1 2; do use "$H"; say "head $r"; use "$B"; say "base $r"; done; } | tee "$ADHOC_OUT/pair.txt"

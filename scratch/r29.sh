#!/bin/bash
# Review of pull request 29, not for merging: own functions at the base and at the head on one runner. scratch/r29.sh BASE NAME...
b=$1; shift; grep -m1 "model name" /proc/cpuinfo | tee -a $ADHOC_OUT/all.txt
r() { for n in "$@"; do for p in armv6m armv7m; do [ -f scratch/ex/$n-$p.elf ] || continue; out=$(mktemp -d); export CMLOG=$out/log; : > $CMLOG
  python3 -m tools.prove --elf scratch/ex/$n-$p.elf --profile $p --signature scratch/ex/$n.json --contract scratch/ex/$n.lean --name $n.contract --out $out > $out/res 2>&1; rc=$?
  echo "$v $n $p exit $rc $(grep -aoE '"(seconds|peak_mb|label|cause)": [^,}]*' $out/res | tr '\n' ' ') starts $(grep -c 'the other run starts' $CMLOG) proof $(grep -c 'other run has a proof' $CMLOG) fails $(grep -c 'the other run fails' $CMLOG) summaries $(grep -c '^with loop' $CMLOG) joined after its end $(awk '/the other run fails/{f=1} f&&/^call joined/{k++} END{print k+0}' $CMLOG)" | tee -a $ADHOC_OUT/all.txt; done; done; }
v=head; r "$@"
git fetch -q origin $b; git checkout -q $b -- CortexM && lake build CortexM.Prove CC2Lean checkproof > $ADHOC_OUT/b.txt 2>&1; echo "base build $?" | tee -a $ADHOC_OUT/all.txt; v=base; r "$@"

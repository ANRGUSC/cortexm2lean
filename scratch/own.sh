#!/bin/bash
# Own functions at the head and, with BASE=commit as the first argument, at that commit. scratch/own.sh armv6m BASE|- NAME...
p=$1; b=$2; shift 2; grep -m1 "model name" /proc/cpuinfo | tee -a $ADHOC_OUT/own.txt
r() { for n in "$@"; do out=$(mktemp -d); export CMLOG=$out/log; : > $CMLOG
  python3 -m tools.prove --elf scratch/ex/$n-$p.elf --profile $p --signature scratch/ex/$n.json --contract scratch/ex/$n.lean --name $n.contract --out $out > $out/res 2>&1; rc=$?
  echo "$v $n exit $rc $(grep -aoE '"(seconds|peak_mb|label|cause)": [^,}]*' $out/res | tr '\n' ' ') paths $(grep -c 'path .* ends' $CMLOG) second run $(grep -c 'the other run starts' $CMLOG) proof $(grep -c 'other run has a proof' $CMLOG) $(grep -h '^division' $CMLOG | sort | uniq -c | tr '\n' ' ' | cut -c1-300)" | tee -a $ADHOC_OUT/own.txt
  cp $CMLOG $ADHOC_OUT/$v-$n.log 2>/dev/null; tail -c 40000 $CMLOG > $ADHOC_OUT/$v-$n.log; grep -v '^{' $out/res | tail -c 3000 > $ADHOC_OUT/$v-$n.txt; done; }
v=head; r "$@"
if [ $b != - ]; then git fetch -q origin $b; git checkout -q $b -- CortexM && git diff --name-only --diff-filter=A $b HEAD -- CortexM | xargs -r rm -f; lake build CortexM.Prove CC2Lean checkproof > $ADHOC_OUT/b.txt 2>&1; echo "base build $?" | tee -a $ADHOC_OUT/own.txt; v=base; r "$@"; fi
exit 0

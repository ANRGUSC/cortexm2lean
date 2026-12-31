#!/bin/bash
# Measurement only: own controls at the head and with the prover of the base. scratch/ctl.sh BASE NAME...
b=$1; shift
r() { for n in "$@"; do for p in armv6m armv7m; do python3 -m tools.prove --elf examples/functions/elf/$n-$p.elf --profile $p --signature examples/functions/contracts/$n.json --contract examples/functions/contracts/$n.lean --name $n.contract --out t/$v/$n$p > o.txt 2>&1; echo "$v $n $p $(grep -aoE '"(seconds|peak_mb|label|cause)": [^,}]*' o.txt | tr '\n' ' ')" | tee -a $ADHOC_OUT/ctl.txt; f=$(find t/$v/$n$p -name "*meets*.out" | head -1); head -c 6000 $f > $ADHOC_OUT/$v-$n-$p.txt; done; done; }
v=head; r "$@"
git fetch -q origin $b; git checkout -q $b -- CortexM && lake build CortexM.Prove CC2Lean checkproof > $ADHOC_OUT/b.txt 2>&1; echo "base build $?" | tee -a $ADHOC_OUT/ctl.txt; v=base; r "$@"

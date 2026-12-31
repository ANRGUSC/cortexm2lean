#!/bin/bash
# Measurement only: the new example with the prover's log. Own example: its goals may be shown.
P=dim_lamp; for p in armv6m armv7m; do CMLOG=$ADHOC_OUT/log-$p.txt timeout 100 python3 -m tools.prove --elf examples/functions/elf/$P-$p.elf --profile $p --signature examples/functions/contracts/$P.json --contract examples/functions/contracts/$P.lean --name $P.contract --out t/$P$p > $ADHOC_OUT/tool-$p.txt 2>&1; tail -c 1500 $ADHOC_OUT/tool-$p.txt
grep -avE "pc [0-9]+ steps" $ADHOC_OUT/log-$p.txt | head -c 60000 > x; mv x $ADHOC_OUT/log-$p.txt; for o in $(find t/$P$p -name "*.out"); do head -c 20000 $o > $ADHOC_OUT/$(basename $o)-$p.txt; done; done
exit 0

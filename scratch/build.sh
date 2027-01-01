#!/bin/bash
# Build the prover of this branch and return the errors.
s=$SECONDS; lake build CortexM.Prove CC2Lean checkproof > /tmp/b.txt 2>&1; echo "build exit $? seconds $((SECONDS-s))" | tee $ADHOC_OUT/build.txt
awk '/error:/{p=1;n=0} /warning:/{p=0} p&&n<40{print substr($0,1,400);n++}' /tmp/b.txt | head -c 60000 >> $ADHOC_OUT/build.txt
grep -E "warning|Built.*(Soft|Rout|Shift|Main|Exec)" -A3 /tmp/b.txt | grep -E "SoftDiv|Routine|ShiftSub|Built" | cut -c1-200 >> $ADHOC_OUT/build.txt; exit 0

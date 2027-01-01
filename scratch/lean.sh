#!/bin/bash
# Compile single prover files of this branch and return the errors; each has 6 minutes. scratch/lean.sh FILE...
lake build CortexM.Prove.Loop CortexM.Prove.Exec > "$ADHOC_OUT/deps.txt" 2>&1; echo "deps exit $?"
one() { f=$1; timeout 360 lake env lean -M 2800 -Dprofiler=true -Dprofiler.threshold=2000 -o .lake/build/lib/lean/CortexM/Prove/$f.olean -i .lake/build/lib/lean/CortexM/Prove/$f.ilean CortexM/Prove/$f.lean > /tmp/$f.txt 2>&1; echo "$f exit $? seconds $SECONDS" | tee -a "$ADHOC_OUT/exits.txt"
  { awk '/CLOCK/{split($0,a,"CLOCK ");split(a[2],b," ");if(l)print "theorem",l,(b[2]-t)/1000,"s";l=b[1];t=b[2]}' /tmp/$f.txt; grep -E " took " /tmp/$f.txt | sort | uniq -c | sort -rn | head -30; awk '/: error:/{p=1;n=0} /: warning:/{p=0} p&&n<45{print substr($0,1,300);n++}' /tmp/$f.txt; } | head -c 60000 > "$ADHOC_OUT/$f.txt"; }
for f in Routine ShiftSub SoftDivA; do one $f; done
for f in "$@"; do one $f & done; wait
exit 0

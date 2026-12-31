#!/bin/bash
# Compile single prover files of this branch and return the errors. scratch/lean.sh FILE...
lake build CortexM.Prove.Loop CortexM.Prove.Exec > "$ADHOC_OUT/deps.txt" 2>&1; echo "deps exit $?"
for f in "$@"; do lake env lean -M 5000 -Dprofiler=true -Dprofiler.threshold=2000 -o .lake/build/lib/lean/CortexM/Prove/$f.olean -i .lake/build/lib/lean/CortexM/Prove/$f.ilean CortexM/Prove/$f.lean > /tmp/$f.txt 2>&1; echo "$f exit $?"
  { grep -E " took " /tmp/$f.txt | sort | uniq -c | sort -rn | head -30; awk '/: error:/{p=1;n=0} /: warning:/{p=0} p&&n<45{print substr($0,1,300);n++}' /tmp/$f.txt; } | head -c 60000 > "$ADHOC_OUT/$f.txt"; done
exit 0

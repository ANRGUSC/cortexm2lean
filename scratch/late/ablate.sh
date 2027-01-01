#!/bin/bash
# D34 in the late run with one rule off at a time: seconds, MB and general causes only. ablate.sh PROFILE RULE...
grep -m1 "model name" /proc/cpuinfo
for r in "${@:2}"; do echo "== off: $r" >> "$ADHOC_OUT/diag.txt"; python3 scratch/cm-d34/diag.py $1 D34 300 CMLATE=1 CMOFF=$r MeetsContract; done; exit 0

#!/bin/bash
# D34 in the late run alone with fewer bit rules: seconds, MB, causes. wires.sh PROFILE LIST...   Diagnosis only.
grep -m1 "model name" /proc/cpuinfo; export TACTIC=prove_contract_late
for w in "${@:2}"; do echo "== $w" >> "$ADHOC_OUT/diag.txt"; if [ $w = all ]; then unset CMWIRES; else export CMWIRES=$w; fi; python3 scratch/diag.py $1 D34 200 MeetsContract; done; exit 0

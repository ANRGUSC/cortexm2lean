#!/bin/bash
# How often the second attempts of this branch run in a cohort row: counts only. scratch/d42.sh PROFILE ID
CMLOG=/tmp/t python3 bench/prove.py $1/$2 > /tmp/o 2>&1
{ echo "path ends that failed once $(grep -c '^path end' /tmp/t)"; echo "steps $(grep -c ' pc ' /tmp/t)"; echo "block or cut lines $(grep -c 'tt: block' /tmp/t)"; echo "bounds lines $(grep -c '^bounds:' /tmp/t)"; echo "summaries runs $(grep -c 'with loop summaries' /tmp/t)"; echo "other run $(grep -c 'the other run' /tmp/t)"; } | tee "$ADHOC_OUT/$1-$2.txt"

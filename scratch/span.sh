#!/bin/bash
# Measurement only, not for merging: when the second run of a cohort row starts and ends (numbers only). scratch/span.sh PROFILE/ID...
for id in "$@"; do
  w=$(mktemp -d); export CMLOG=$w/log.txt; touch $CMLOG
  CORTEXM_EVIDENCE=$w/ev PROVE_PARALLEL=1 python3 bench/prove.py $id 2>/dev/null | grep -oE "D[0-9]+ .*(unconditional|contradicted|inconclusive) +[0-9.]+" | cut -c1-80
  f=$(head -1 $CMLOG | grep -oE "^[0-9]+"); echo "$id first $f"
  grep -oE "^[0-9]+ (the other run (starts|has a proof|fails)|path (1|16) ends)" $CMLOG | sort -u | while read t r; do echo "$id $((t - f)) ms $r"; done
  echo "$id joined $(grep -c '^call joined' $CMLOG) not joined $(grep -c '^call not joined' $CMLOG) paths $(grep -c 'path .* ends' $CMLOG)"
done | tee "$ADHOC_OUT/span.txt"
exit 0

#!/bin/bash
# Diagnosis of cohort rows: numbers and general causes only. scratch/diag.sh PROFILE ID...
P=$1; shift
for i in "$@"; do
  CMSYNC=1 CMTT=1 CMLOG=/tmp/$i.trace python3 bench/prove.py $P/$i > /tmp/$i.out 2>&1
  grep -E "^stride|cut:|^bounds:|^cases|tt: (block|runs|bits|nodes|table index|too many)|no table at|^path end|^tt:|path .* ends" /tmp/$i.trace \
   | sed -E 's/ of \(.*//; s/numbers of the contract.*/numbers/; s/ false for.*/ false/; s/values \[.*/values/; s/(too many input bits).*/\1/; s/(not solved).*/\1/; s/cut try.*/try/; s/(order|unfold|equal).*/\1/' \
   | cut -c1-100 | uniq -c | tail -120 > "$ADHOC_OUT/$P-$i.txt"
done

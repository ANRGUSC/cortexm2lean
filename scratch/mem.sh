#!/bin/bash
# Memory over the steps of a cohort row: numbers and step kinds only. scratch/mem.sh PROFILE ID
CMSYNC=1 CMTT=1 CMLOG=/tmp/t python3 bench/prove.py $1/$2 > /tmp/o 2>&1 &
pid=$!; : > /tmp/m; touch /tmp/t
while kill -0 $pid 2>/dev/null; do r=$(ps -eo rss=,comm= | awk '$2 ~ /^(lean|checkproof)/{s+=$1} END{print int(s/1024)}'); k=$(tail -n 200 /tmp/t | grep -E "^kernel|cut:|tt: (block|runs|bits|nodes)|stride| pc |ends" | tail -1 | sed -E 's/values \[.*/values/' | cut -c1-70); echo "$r | $k | $(wc -l < /tmp/t)"; sleep 1; done > /tmp/m
{ awk -F'|' '{ if ($2!=l) {print; l=$2} else p=$0 } END{print p}' /tmp/m | tail -60; grep "^kernel" /tmp/t | sort -k2 -n -r | head -8; } > "$ADHOC_OUT/mem.txt"

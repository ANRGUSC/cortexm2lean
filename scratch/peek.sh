#!/bin/bash
rm -f /tmp/trace
# peek.sh NAME PROFILE TACTICFILE SECONDS
ulimit -v 14000000; CMONE=1 CMSYNC=1 CMROUNDS=${CMROUNDS-1} CMLOG=/tmp/trace python3 scratch/peek.py scratch/ex $1 $2 $3 ${4:-200} > "$ADHOC_OUT/$1-$2.txt" 2>&1
[ -f /tmp/trace ] && tail -c 300000 /tmp/trace > "$ADHOC_OUT/$1-$2.trace.txt"
grep -a -A60 "^round\|^premise\|^at the end\|^goal by\|^named\|a premise\|matched the\|^path end\\|^kernel\|dbg \|^open:" /tmp/trace | grep -av " pc \|^fnf\|^tt:" | head -c 400000 > "$ADHOC_OUT/$1-$2.key.txt"; grep -a dbgtry /tmp/trace | tail -12 >> "$ADHOC_OUT/$1-$2.key.txt"
tail -3 "$ADHOC_OUT/$1-$2.txt" | cut -c1-200

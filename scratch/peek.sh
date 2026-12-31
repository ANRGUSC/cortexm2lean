#!/bin/bash
# peek.sh NAME PROFILE TACTICFILE SECONDS
CMROUNDS=${CMROUNDS-1} CMLOG=/tmp/trace python3 scratch/peek.py scratch/ex $1 $2 $3 ${4:-200} > "$ADHOC_OUT/$1-$2.txt" 2>&1
[ -f /tmp/trace ] && tail -c 300000 /tmp/trace > "$ADHOC_OUT/$1-$2.trace.txt"
tail -3 "$ADHOC_OUT/$1-$2.txt" | cut -c1-200

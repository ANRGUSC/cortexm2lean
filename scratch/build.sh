#!/bin/bash
# compile the prover and return the messages of files that fail; then, if it builds, look at an example: build.sh [NAME PROFILE TACTICFILE SECONDS]
lake build CortexM.Prove CC2Lean checkproof > /tmp/b.txt 2>&1; rc=$?
grep -v "^✔\|^ℹ\|linter\|^$" /tmp/b.txt | head -c 60000 > "$ADHOC_OUT/build.txt"
[ $rc = 0 ] || exit 1
[ -n "$1" ] && exec bash scratch/peek.sh "$@"

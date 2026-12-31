#!/bin/bash
# Test of the hosted script mode with --no-build: build the prover here and bring the whole log back as a file (errors of our own code, nothing of the cohort).
lake build CortexM.Prove CC2Lean checkproof > "$ADHOC_OUT/build-full.txt" 2>&1
code=$?
tail -c 200000 "$ADHOC_OUT/build-full.txt" > "$ADHOC_OUT/build.txt"; rm "$ADHOC_OUT/build-full.txt"
echo "build exit status $code"
echo "lines with error $(grep -c 'error' "$ADHOC_OUT/build.txt")"
exit $code

#!/bin/bash
# Measurement only: build the prover and return the compiler's messages.  hosted-run cortexm2lean COMMIT scratch/build.sh --no-build
lake build CortexM.Prove CC2Lean checkproof > "$ADHOC_OUT/build.txt" 2>&1; rc=$?
grep -c "error" "$ADHOC_OUT/build.txt" | sed 's/^/errors /'
echo "build exit $rc"
exit 0

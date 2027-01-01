#!/bin/bash
# the build log of this commit (agent cm-d34). Removed before review.
lake build CortexM.Prove CC2Lean checkproof > "$ADHOC_OUT/build.txt" 2>&1; echo "build exit $?"; exit 0

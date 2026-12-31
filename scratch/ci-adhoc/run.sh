#!/bin/bash
# Test of the hosted script mode (agent ci-adhoc): the pinned Lean, then one of this repository's own example functions through the tool's driver.
# Usage: bash scratch/ci-adhoc/run.sh [EXAMPLE]
set -u
example=${1:-round_up8}
echo "lean version"
lake env lean --version
echo "cohort folder set $([ -d "${CC2LEAN_COHORT:-/none}" ] && echo yes || echo no) images set $([ -d "${ADHOC_IMAGES:-/none}" ] && echo yes || echo no) given inputs set $([ -f "${CC2LEAN_COUNTEREXAMPLES:-/none}" ] && echo yes || echo no)"
echo "processors $(nproc)"
python3 examples/functions/run.py "$example" > "$ADHOC_OUT/driver.txt" 2>&1
code=$?
echo "driver exit status $code"
echo "example $example profiles proved $(grep -c ' proved ' "$ADHOC_OUT/driver.txt")"
tail -n 1 "$ADHOC_OUT/driver.txt"
exit $code

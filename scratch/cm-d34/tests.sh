#!/bin/bash
# the tests of the proof tool on a hosted runner (agent cm-d34). Removed before review.
python3 -m pip install -q unicorn==2.1.4 2>/dev/null || python3 -m pip install -q --break-system-packages unicorn==2.1.4
export CI=1
lake build CortexM.Prove CC2Lean checkproof > "$ADHOC_OUT/build.txt" 2>&1; echo "build exit $?"
env -u CC2LEAN_COHORT -u CC2LEAN_COUNTEREXAMPLES lake env python3 -m unittest -v ${@:-tests.test_prove tests.test_cohort tests.test_scorecard} > "$ADHOC_OUT/tests.txt" 2>&1; r=$?
grep -E "^(test|FAIL|ERROR|Ran|OK)" "$ADHOC_OUT/tests.txt" | cut -c1-200; exit $r

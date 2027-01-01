#!/bin/bash
# one case of test_sorted_runs on the merged tree: the label of a proof from a writable table. Not for merging.
lake env python3 - <<'P' 2>&1 | tee "$ADHOC_OUT/one.txt"
import sys; sys.path.insert(0, ".")
from tests.test_prove import Prove, ROOT
rc, row = Prove().example("tier_staged", elf=ROOT / "tests/fixtures/runs/writable.elf")
print("exit", rc, {k: row.get(k) for k in ("label", "claim", "cause", "any_data", "start", "seconds", "peak_mb")})
P
exit 0

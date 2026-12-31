#!/bin/bash
# controls of the reviewer (r_shift, r_count, q_turns) and the examples of this branch: one plain line each
X=scratch/cm28/ex
for n in r_shift r_count q_turns; do for p in armv7m armv6m; do [ -f $X/$n-$p.elf ] || continue
  python3 -m tools.prove --elf $X/$n-$p.elf --profile $p --signature $X/$n.json --contract $X/$n.lean --name $n.contract --out /tmp/c-$n-$p > /tmp/o.txt 2>&1
  tail -1 /tmp/o.txt | python3 -c "import sys,json; l=sys.stdin.read(); d=json.loads(l[:l.rindex('}')+1]); print('$n','$p',d.get('label'),d.get('seconds'),d.get('peak_mb'),d.get('cause'))"
done; done | tee "$ADHOC_OUT/controls.txt"
python3 examples/functions/run.py organ_wind organ_puffs latch_of frost_level seat_price gauge_volume > /tmp/ex.txt 2>&1
sed -E "s/'elf_sha256'.*//; s/'callable'.*'label'/'label'/" /tmp/ex.txt | cut -c1-170 | tee "$ADHOC_OUT/examples.txt"

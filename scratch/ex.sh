#!/bin/bash
# own examples, one plain line each, and the control with several lists: scratch/ex.sh NAME...
python3 examples/functions/run.py "$@" > /tmp/ex.txt 2>&1
sed -E "s/'elf_sha256'.*//; s/'callable'.*'label'/'label'/; s/, 'claim'.*//" /tmp/ex.txt | cut -c1-170 | tee "$ADHOC_OUT/examples.txt"
python3 - > /tmp/split.lean <<'Y'
import re
s=open('examples/functions/contracts/seat_zone.lean').read()
m=re.search(r"def zones : List \(Nat × Nat\) := \[(.*?)\]\n",s,re.S); r=re.findall(r"\(\d+, ?\d+\)",m[1])
print(s.replace(m[0],''.join(f"def {k} : List (Nat × Nat) := [{', '.join(r[i*100:i*100+100])}]\n" for i,k in enumerate(('front','middle','back')))+"def zones : List (Nat × Nat) := front ++ middle ++ back\n"))
Y
for p in armv7m armv6m; do python3 -m tools.prove --elf examples/functions/elf/seat_zone-$p.elf --profile $p --signature examples/functions/contracts/seat_zone.json --contract /tmp/split.lean --name seat_zone.contract --out /tmp/sp-$p > /tmp/sp.txt 2>&1
 echo "several_lists $p $(tail -1 /tmp/sp.txt | grep -oE '"(seconds|label|cause)": ("[^"]*"|[0-9.]+)' | head -3 | tr '\n' ' ')"; done | tee -a "$ADHOC_OUT/examples.txt"

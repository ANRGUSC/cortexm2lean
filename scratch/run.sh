#!/bin/bash
# Measurement only: the new example, and the loops of tests/fixtures/meters with their labels.
python3 examples/functions/run.py dim_lamp
python3 -m unittest tests.test_prove -k test_counters -v 2>&1 | tail -30
mkdir -p t; python3 - <<'P'
import sys,pathlib; sys.path.insert(0,'tests/fixtures/meters'); import meters
for n in meters.CASES: meters.write(pathlib.Path('t'), n)
P
for n in tickets stairs bucket candles; do CMLOG=$ADHOC_OUT/$n.txt python3 -m tools.prove --elf tests/fixtures/meters/$n-armv7m.elf --profile armv7m --signature t/$n.json --contract t/$n.lean --name $n.contract --out t/o$n --seconds 40 | tail -1 | cut -c1-300
grep -a "^loop" $ADHOC_OUT/$n.txt | tail -4 | cut -c1-300 > $ADHOC_OUT/$n.loops.txt; rm $ADHOC_OUT/$n.txt; grep -a "summaries" -r t/o$n --include=*.out | cut -c1-200 >> $ADHOC_OUT/$n.loops.txt; done
P=dim_lamp; python3 -m tools.prove --elf examples/functions/elf/$P-armv6m.elf --profile armv6m --signature examples/functions/contracts/$P.json --contract examples/functions/contracts/$P.lean --name $P.contract --out t/$P | tail -1; grep -rh summaries t/$P --include=*.out | tee $ADHOC_OUT/dim.txt

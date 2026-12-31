#!/bin/bash
# Own controls that stay open: what is the goal? Scratch, not for merging.
D=scratch/cm25; C=$(command -v clang-18 || command -v clang); L=$(command -v ld.lld-18 || command -v ld.lld); W=$(mktemp -d); p=armv7m
for n in pick_ok skip_ok turned_ok join_ok lop_ok stamp_ok; do f=${n%_ok}
  $C -Os -ffreestanding -fno-builtin -ffunction-sections --target=thumbv7m-none-eabi -c $D/a.c -o $W/o && $L -static --gc-sections --build-id=none -T bench/image.ld -e $f -u $f $W/o -o $W/$n.elf
  python3 -m tools.prove --elf $W/$n.elf --profile $p --signature $D/$n.json --contract $D/$n.lean --name $n.contract --out $W/$n --seconds 200 > $W/log 2>&1
  { echo "=== $n"; tail -c 2500 $W/log; for f in $(find $W/$n -name '*.txt'); do echo "-- $f"; tail -c 3500 $f; done; } > $ADHOC_OUT/$n.txt
done

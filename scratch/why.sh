#!/bin/bash
# Own loops of the independent review of pull request 26, with the prover's log. Scratch, not for merging.
D=scratch/cm26-loops; C=$(command -v clang-18 || command -v clang); L=$(command -v ld.lld-18 || command -v ld.lld); W=$(mktemp -d); p=armv6m
for k in 1 2 3; do for n in "$@"; do
  f=$(python3 -c "import json;print(json.load(open('$D/names.json'))['$n'])")
  $C -Os -ffreestanding -fno-builtin -ffunction-sections --target=thumbv6m-none-eabi -c $D/a.c -o $W/o && $L -static --gc-sections --build-id=none -T bench/image.ld -e $f -u $f $W/o -o $W/$n.elf || exit 1
  CMLOG=$W/$n-$k.log python3 -m tools.prove --elf $W/$n.elf --profile $p --signature $D/$n.json --contract $D/$n.lean --name $n.contract --out $W/$n-$k --seconds 120 > $W/out 2>&1
  { echo "== $n $k: $(grep -o '"label": *"[a-z ]*"\|"cause": *"[a-z ]*"\|"seconds": *[0-9.]*' $W/out | tr '\n' ' ')"
    echo "plans found $(grep -c 'steps #' $W/$n-$k.log), no summary $(grep -c 'no summary' $W/$n-$k.log), instructions $(grep -c ' pc ' $W/$n-$k.log)"
    grep -n 'loop [0-9]*:\|with loop summaries\|^plan \|condition 64\|filled' $W/$n-$k.log | cut -c1-260 | head -40; } >> $ADHOC_OUT/why.txt
done; done

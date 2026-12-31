#!/bin/bash
# own examples, one plain line each: scratch/ex.sh NAME...
python3 examples/functions/run.py "$@" > /tmp/ex.txt 2>&1
sed -E "s/'elf_sha256'.*//; s/'callable'.*'label'/'label'/; s/, 'claim'.*//" /tmp/ex.txt | cut -c1-170 | tee "$ADHOC_OUT/examples.txt"

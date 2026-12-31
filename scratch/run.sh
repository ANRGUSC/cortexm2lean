#!/bin/bash
# own examples: names as arguments; keeps one plain line for each
python3 examples/functions/run.py "$@" > /tmp/ex.txt 2>&1
grep -E "proved|PROVED" /tmp/ex.txt | sed -E 's/\{.*"cause": "([^"]*)".*/ cause \1/; s/\{.*"label": "([a-z]*)".*/ label \1/' | cut -c1-200 | tee "$ADHOC_OUT/examples.txt"

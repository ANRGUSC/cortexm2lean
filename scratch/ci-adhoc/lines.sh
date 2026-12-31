#!/bin/bash
# Test of the hosted script mode: 5,000 lines, of which only the end comes back.
for i in $(seq 1 "${1:-5000}"); do echo "line $i of the long output"; done
echo "the last line"

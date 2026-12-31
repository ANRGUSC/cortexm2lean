#!/bin/bash
lake env lean scratch/cm-d34/low.lean > "$ADHOC_OUT/low.txt" 2>&1; echo "exit $?"; exit 0

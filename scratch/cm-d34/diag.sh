#!/bin/bash
# Diagnosis of one cohort function (agent cm-d34): numbers and general causes only. NOT FOR MERGING.
# usage: diag.sh PROFILE ID SECONDS [NAME=1 ...] CLAIM...
grep -m1 "model name" /proc/cpuinfo
python3 scratch/cm-d34/diag.py "$@"

#!/bin/bash
grep -m1 "model name" /proc/cpuinfo; python3 scratch/who.py "$@"; exit 0

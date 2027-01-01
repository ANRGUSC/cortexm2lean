#!/bin/bash
CMLOG=/tmp/cm lake env lean scratch/t.lean > $ADHOC_OUT/t.txt 2>&1; cat /tmp/cm >> $ADHOC_OUT/t.txt; exit 0

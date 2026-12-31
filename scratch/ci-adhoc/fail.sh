#!/bin/bash
# Test of the hosted script mode: a script that fails with exit status 3.
echo "this script fails on purpose"
echo "a message on standard error" >&2
exit 3

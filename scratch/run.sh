#!/bin/bash
# own examples: names as arguments
python3 examples/functions/run.py "$@" 2>&1 | cut -c1-600

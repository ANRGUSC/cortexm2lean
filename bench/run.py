#!/usr/bin/env python3
"""One command for measures 2 and 3 on the development cohort. See tools/cohort/run.py."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'tools/cohort'))
import run
if __name__ == '__main__':
    run.main()

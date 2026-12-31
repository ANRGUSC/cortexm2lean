#!/bin/bash
# Test of the hosted script mode: limits.sh memory  takes more memory than the limit; limits.sh time  runs longer than a limit of one minute.
case ${1:-} in
  memory) python3 -c "
import sys
held = []
for k in range(80):
    held.append(bytearray(b'x') * (100 * 2 ** 20))
    print('holding', (k + 1) * 100, 'megabytes', flush=True)
"; echo "python ended with status $?" ;;
  time) echo "sleeping"; sleep 300; echo "this line must not appear" ;;
  *) echo "limits.sh memory or time"; exit 2 ;;
esac

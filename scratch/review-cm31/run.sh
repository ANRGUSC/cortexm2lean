python3 scratch/review-cm31/readers.py > "$ADHOC_OUT/readers.txt" 2>&1; a=$?
python3 scratch/review-cm31/attack.py > "$ADHOC_OUT/attack.txt" 2>&1; b=$?
exit $((a+b))

#!/usr/bin/env bash
# Python 3.9+ standard library only. Refuse optimized execution.
set -euo pipefail
cd "$(dirname "$0")"
python3 -c 'import sys; sys.exit(0 if __debug__ else "Python assertions required")'
python3 capped_model.py
python3 noncommutative.py
table=$(mktemp)
trap 'rm -f -- "$table"' EXIT
python3 bs_exact.py > "$table"
diff -u bs_exact.json "$table"
echo "BS square: all 36 entries verified; 21 product values; periods 12 x 18."
echo "PASS: exact finite checks; universal claims are not inferred by testing."

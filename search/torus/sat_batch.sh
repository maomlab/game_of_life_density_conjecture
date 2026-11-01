#!/bin/sh
# period-p tori beyond the exhaustive 32-cell range; shell timeout per instance
run() { timeout $5 python3 pk_sat.py $1 $2 $3 $4 1e9 2>/dev/null | head -1 || true; r=$?; }
for args in "6 6 1 2" "6 6 2 2" "6 6 3 2" "7 5 0 2" "7 5 2 2" "6 6 0 3" "6 6 0 4" "7 6 0 2" "8 5 0 2" "7 7 0 2" "8 6 0 2"; do
  out=$(timeout 3600 python3 pk_sat.py $args 1e9 2>/dev/null | head -1)
  [ -z "$out" ] && out="torus $args: timeout (3600s)"
  echo "$out"
done

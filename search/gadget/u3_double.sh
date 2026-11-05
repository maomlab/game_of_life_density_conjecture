#!/bin/bash
# U3 on the double-stripe backgrounds (complementary period-2 oscillators): strip graphs for
# widths 2..6, then the termination test at widths 4..6.
for c in "dvstripes:0,0 dvstripes:0,0" "dvstripes:0,0 dvstripes:1,0" "dvstripes:0,0 dvstripes:2,0"; do
  echo "=== $c"; python3 strip_wire.py 2 $c 3 4 5 6
done
for w in 2 3 4 5 6; do
  for k in 0 1 2 3; do echo "=== dhstripes width $w shift $k"; python3 strip_wire.py $w dhstripes:0,0 dhstripes:0,$(( (w + k) % 4 )); done
done
python3 u3_terminate.py double 4 5 6

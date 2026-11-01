#!/bin/sh
for M in 8 10 12 14; do
  for p in 1 2 3 4 6; do python3 defect_sat.py stripes $M $p 900 | head -1; done
  for p in 2 4 6; do python3 defect_sat.py thick $M $p 900 | head -1; done
done

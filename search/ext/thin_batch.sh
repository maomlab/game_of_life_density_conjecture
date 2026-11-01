#!/bin/sh
# coarse-feature tests on the 3x5 period-2 window (p2thin.py); run after the GPU is free
cd "$(dirname "$0")"
while pgrep -f "st_gpu.py 3 5 2" > /dev/null; do sleep 20; done
for args in "5 0 4 full" "5 1 3 none" "5 1 3 rotor" "5 1 3 stator" "5 1 3 live0" "5 1 3 any" "5 1 4 none" "5 2 2 none"; do
  python3 p2thin.py $args 2>&1 | grep -E "RESULT|patterns|Error|Traceback"
done

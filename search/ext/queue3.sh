#!/bin/sh
cd "$(dirname "$0")"
while kill -0 "$1" 2>/dev/null; do sleep 20; done
for args in "3 6 3 3" "3 7 3 3" "3 7 3 4" "3 8 3 3"; do
  timeout 7200 python3 p2shape_gpu.py $args 2>&1 | grep -E "RESULT|patterns|Error|Traceback|MemoryError"
done > shape_batch2.log

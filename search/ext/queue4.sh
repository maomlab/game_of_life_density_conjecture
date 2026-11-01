#!/bin/sh
cd "$(dirname "$0")"
while kill -0 "$1" 2>/dev/null; do sleep 20; done
for args in "5 3" "6 4" "6 3"; do
  timeout 7200 python3 st_shape_gpu.py $args 2>&1 | grep -E "RESULT|patterns|Error|Traceback|MemoryError"
done > st_shape_batch.log

#!/bin/sh
# sequential GPU queue: wait for the thin batch (by PID), then the period-2 certificate LP, then shapes
cd "$(dirname "$0")/.."
while kill -0 "$1" 2>/dev/null; do sleep 20; done
python3 ext/pk_gpu.py 0 0 2 3 5 > ext/pk_0_0_2_35.log 2>&1
cd ext
for args in "3 5 3 5" "3 6 3 4" "3 6 3 5" "3 7 3 5"; do
  timeout 7200 python3 p2shape_gpu.py $args 2>&1 | grep -E "RESULT|patterns|Error|Traceback|MemoryError"
done > shape_batch.log

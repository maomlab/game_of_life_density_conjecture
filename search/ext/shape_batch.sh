#!/bin/sh
cd "$(dirname "$0")"
sleep 60
while pgrep -f "thin_batch.sh|pk_gpu.py|st_gpu.py" > /dev/null; do sleep 20; done
for args in "3 5 3 5" "3 6 3 4" "3 6 3 5" "3 7 3 5"; do
  timeout 7200 python3 p2shape_gpu.py $args 2>&1 | grep -E "RESULT|patterns|Error|Traceback|MemoryError"
done

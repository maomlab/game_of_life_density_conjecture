#!/bin/bash
# Build the orbit-check modules of the symmetric vertical-period proof, at most JOBS Lean processes
# of this proof at a time (counting the facts modules), then the theorem module.
# usage: search/vsym_build.sh P JOBS
P=$1; JOBS=${2:-3}
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
mkdir -p search/logs/vsym$P
running() { ps -Ao command | grep "bin/lean" | grep -c "VSym${P}"; }
n=$(ls GolDensity/Certs/VSym${P}Orb*.lean | wc -l)
for k in $(seq 0 $((n - 1))); do
  while [ "$(running)" -ge "$JOBS" ]; do sleep 20; done
  ( /usr/bin/time -l lake build GolDensity.Certs.VSym${P}Orb$k > search/logs/vsym$P/orb_$k.log 2>&1
    echo "module $k: $(grep -E 'error|Built' search/logs/vsym$P/orb_$k.log | tail -1)" >> search/logs/vsym$P/queue.out ) &
  sleep 30
done
wait
lake build GolDensity.VPeriod${P}Sym > search/logs/vsym$P/theorem.log 2>&1
echo "theorem module: $(grep -E 'error|Build completed' search/logs/vsym$P/theorem.log | tail -1)" >> search/logs/vsym$P/queue.out
echo QUEUE DONE >> search/logs/vsym$P/queue.out

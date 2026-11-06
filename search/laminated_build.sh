#!/bin/bash
# Build the bitsliced laminated-configuration proof: the data module, the check modules JOBS at a
# time, then the theorem module.  usage: search/laminated_build.sh W TAG FILES JOBS  (TAG: V, H or D)
W=$1; TAG=$2; FILES=$3; JOBS=${4:-2}
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
mkdir -p search/logs/laminated
lake build GolDensity.Laminated GolDensity.Certs.Lam${W}${TAG}Data > search/logs/laminated/data_${W}${TAG}.log 2>&1
echo "data module: $(tail -1 search/logs/laminated/data_${W}${TAG}.log)"
seq 0 $((FILES - 1)) | xargs -P "$JOBS" -I{} sh -c \
  "/usr/bin/time -l nice -n 10 lake build GolDensity.Certs.Lam${W}${TAG}Chk{} > search/logs/laminated/chk_${W}${TAG}_{}.log 2>&1; \
   echo \"module {} done: \$(grep -c 'error' search/logs/laminated/chk_${W}${TAG}_{}.log) errors\""
lake build GolDensity.Laminated${W}${TAG} > search/logs/laminated/theorem_${W}${TAG}.log 2>&1
echo "theorem module: $(grep -E 'error|Build completed' search/logs/laminated/theorem_${W}${TAG}.log | tail -1)"

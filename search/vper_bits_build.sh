#!/bin/bash
# Build the bitsliced vertical-period proof: the data module, the check modules JOBS at a time,
# then the theorem module.  usage: search/vper_bits_build.sh P FILES JOBS
P=$1; FILES=$2; JOBS=${3:-3}
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
mkdir -p search/logs/vbits
lake build GolDensity.Certs.VBits${P}Data > search/logs/vbits/data_${P}.log 2>&1
echo "data module: $(tail -1 search/logs/vbits/data_${P}.log)"
seq 0 $((FILES - 1)) | xargs -P "$JOBS" -I{} sh -c \
  "/usr/bin/time -l nice -n 10 lake build GolDensity.Certs.VBits${P}Chk{} > search/logs/vbits/chk_${P}_{}.log 2>&1; \
   echo \"module {} done: \$(grep -c 'error' search/logs/vbits/chk_${P}_{}.log) errors\""
lake build GolDensity.VPeriod${P}Bits > search/logs/vbits/theorem_${P}.log 2>&1
echo "theorem module: $(grep -E 'error|Build completed' search/logs/vbits/theorem_${P}.log | tail -1)"

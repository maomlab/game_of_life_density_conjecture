#!/bin/bash
# Build the prefix modules of a vertical-period certificate, JOBS at a time (each lean process
# needs ~18 GB for p = 6), then the theorem module.  usage: search/vper_lean_build.sh P FILES JOBS
P=$1; FILES=$2; JOBS=${3:-3}
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
seq 0 $((FILES - 1)) | xargs -P "$JOBS" -I{} sh -c \
  "nice -n 10 lake build GolDensity.Certs.CertVper${P}Bnb{} > search/logs/vper_lean_${P}_{}.log 2>&1; \
   echo \"module {} done: \$(grep -c 'error' search/logs/vper_lean_${P}_{}.log) errors\""
lake build GolDensity.VPeriod${P} > search/logs/vper_lean_${P}_theorem.log 2>&1
echo "theorem module: $(grep -E 'error|Build completed' search/logs/vper_lean_${P}_theorem.log | tail -1)"

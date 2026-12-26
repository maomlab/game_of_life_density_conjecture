#!/bin/bash
# exact_fast.sh DIR ROUND CLASSES: exact eta = 0 certificate from round ROUND of a split loop (DIR/splitN.npz, edges_rN.*, cert_rN.npz) with the lean sweep
# (search/strip_fast_exact.py), then its files in DIR/exactN_fast.*; to be run once the value of the round is 0.  GPU_LOCK=file: waits for the GPU.
T=$(cd $(dirname $0) && pwd); D=$T/../units/data; O=$1; r=$2
export NVFLAG=--nv BASE_CLASSES=$(realpath $D/$3.json) SKEL_CLASSES=$(realpath $D/Gplus_135_classes.json) SKEL_TABLE=$O/split$r.npz EDGES=$O/edges_r$r WARM=$O/cert_r$r.npz FORBID=${FORBID:-4} OMP_NUM_THREADS=${THR:-5}
exec ${GPU_LOCK:+flock $GPU_LOCK} $T/run.sh python3 search/strip_fast_exact.py $O/exact${r}_fast >> $O/exact${r}_fast.log 2>&1

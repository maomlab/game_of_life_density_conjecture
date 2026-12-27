#!/bin/bash
# levels.sh NAME SECTOR.npy|"" TABLE1:MAXIT1 TABLE2:MAXIT2 ...: all periods, 3 x 6 tie: TABLE1 (coarsest) solved from nothing on the window set, then each finer table from the point before
# (every table refines the one before; a lifted point keeps every row satisfied, which a point carried to more windows does not; 2026-12-27).
# Level i in RUNS/gl-time/ext/NAME/l$i; edges already built can be put there before (edges.*).  FBIG=1: the last level with the streaming solver (strip_big_lp.py).  FROM=i: start at level i.
cd "$(dirname "$0")/../.."; R=${RUNS:-/scratch/maom_root/maom/$USER/gol-density/runs}; D=$PWD/hpc/units/data; O=$R/gl-time/ext/$1; sec=$2; shift 2
export ALL_PERIODS=1 TIME_WIDTH=${TIME_WIDTH:-6} BASE_CLASSES=$D/all_admissible_3103.json SKEL_CLASSES=$D/Gplus_135_classes.json EXT_CACHE_DIR=$R/extcache OMP_NUM_THREADS=${OMP_NUM_THREADS:-2} LOG2CAP=${LOG2CAP:-28} DTYPE=f8 FAST=1 LOG_EVERY=30 OMEGA0=1e-3 OMEGA_MIN=3e-5 CKPT_EVERY=900 TOL=${TOL:-1e-5} LIFT_STEPS=${LIFT_STEPS:-8}
[ -n "$sec" ] && export SECTOR=$sec
i=0; n=$#; prev=
for a in "$@"; do
  i=$((i + 1)); t=${a%:*}; L=$O/l$i; mkdir -p $L; rm -f $L/stop
  if [ $i -ge ${FROM:-1} ]; then
    if [ -n "$prev" ]; then
      python3 search/strip_over.py $t $prev/table.npz $L/table.npz || { echo "level $i does not refine level $((i - 1))" > $L/log.txt; exit 1; }
      export WARM_EDGES=$prev/edges WARM_MU=$prev/ckpt.npz
    else cp $t $L/table.npz; fi
    export SKEL_TABLE=$L/table.npz EDGES=$L/edges CKPT=$L/ckpt.npz; rm -f $L/ckpt.npz
    EDGES_ONLY=1 hpc/tools/run.sh python3 search/strip_implicit_lp.py 1 > $L/edges.log 2>&1 || exit 1
    b=0; [ $i = $n ] && b=${FBIG:-0}
    [ -n "$prev" ] && export WARM=$prev/cert.npz:1
    BIG=$b NVFLAG=--nv MAXIT=${a##*:} SAVE=$L/cert.npz STOP_SOLVE=$L/stop flock $R/gpu.lock hpc/tools/run.sh python3 search/strip_implicit_lp.py 1 > $L/log.txt 2>&1; s=$?; echo "exit $s" >> $L/log.txt; [ $s = 0 ] || exit $s
  fi
  prev=$L
done

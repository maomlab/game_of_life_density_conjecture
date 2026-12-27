#!/bin/bash
# twostep.sh NAME SECTOR.npy|"" FINE_TABLE FINE_EDGES: last-five-letters table on a window set, solved from nothing, then lifted to a table that refines it on the same windows
# results in gl-time/ext/NAME/{coarse,fine}
cd /nfs/turbo/umms-maom/opt/game_of_life_density_conjecture; R=/scratch/maom_root/maom/maom/gol-density/runs; D=$PWD/hpc/units/data; O=$R/gl-time/ext/$1; C=$O/coarse; F=$O/fine; mkdir -p $C $F; rm -f $C/stop $F/stop
export ALL_PERIODS=1 TIME_WIDTH=6 ${2:+SECTOR=$2} BASE_CLASSES=$D/all_admissible_3103.json SKEL_CLASSES=$D/Gplus_135_classes.json EXT_CACHE_DIR=$R/extcache OMP_NUM_THREADS=2 LOG2CAP=${LOG2CAP:-28} DTYPE=f8 FAST=1 LOG_EVERY=30 OMEGA0=1e-3 OMEGA_MIN=3e-5 CKPT_EVERY=900 B5=$R/gl-time/ext/floor_base5/split.npz
if [ ! -s $C/cert.npz ]; then
  SKEL_TABLE=$B5 EDGES=${CEDGES:-$C/edges} EDGES_ONLY=1 hpc/tools/run.sh python3 search/strip_implicit_lp.py 1 > $C/edges.log 2>&1 || exit 1
  SKEL_TABLE=$B5 EDGES=${CEDGES:-$C/edges} TOL=2e-5 MAXIT=${CIT:-40000} SAVE=$C/cert.npz CKPT=$C/ckpt.npz STOP_SOLVE=$C/stop NVFLAG=--nv flock $R/gpu.lock hpc/tools/run.sh python3 search/strip_implicit_lp.py 1 > $C/log.txt 2>&1; echo "exit $?" >> $C/log.txt
fi
[ -s $C/cert.npz ] || exit 1
export SKEL_TABLE=$3 EDGES=$4 WARM_EDGES=${CEDGES:-$C/edges} LIFT_STEPS=${LIFT:-8}
export WARM_MU=$C/ckpt.npz
python3 - "$3" "$B5" $F/table.npz <<'P'
import sys, numpy as np                                    # the table with `old` = the state of the coarse one under each state
z = dict(np.load(sys.argv[1])); T = z['tab'].astype(np.int64); B = np.load(sys.argv[2])['tab'].astype(np.int64)
cs = np.full(len(T), -1, dtype=np.int64); cs[0] = 0; todo = np.array([0])
while len(todo):
    n, m = T[todo], B[cs[todo]]
    q, r = n[n >= 0], m[n >= 0]
    assert (r >= 0).all()
    new = cs[q] < 0
    cs[q[new]] = r[new]
    assert (cs[q] == r).all(), 'not a refinement'
    todo = np.unique(q[new])
np.savez_compressed(sys.argv[3], tab=T.astype(np.int32), old=np.maximum(cs, 0).astype(np.int32))
P
[ $? = 0 ] || { echo "not a refinement" > $F/log.txt; exit 1; }
export SKEL_TABLE=$F/table.npz
EDGES_ONLY=1 hpc/tools/run.sh python3 search/strip_implicit_lp.py 1 > $F/lift.log 2>&1 || exit 1
TOL=1e-5 MAXIT=${FIT:-40000} SAVE=$F/cert.npz CKPT=$F/ckpt.npz STOP_SOLVE=$F/stop WARM=$C/cert.npz:1 NVFLAG=--nv flock $R/gpu.lock hpc/tools/run.sh python3 search/strip_implicit_lp.py 1 > $F/log.txt 2>&1; echo "exit $?" >> $F/log.txt

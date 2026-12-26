#!/bin/bash
# letters.sh LOOPDIR ROUND TABLE CLASSES FORBID OUT THREADS MAXIT: solve round ROUND of a loop with a finer table (search/strip_mirror.py, with_letters), started from the round's own point
T=$(dirname $0); R=/scratch/maom_root/maom/$USER/gol-density/runs; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units/data; O=$6
EXT_CACHE_DIR=$R/extcache BASE_CLASSES=$D/$4.json SKEL_CLASSES=$D/Gplus_135_classes.json FORBID=$5 OMP_NUM_THREADS=$7 TOL=${TOL:-1e-5} MAXIT=$8 DTYPE=f8 LOG2CAP=26 LOG_EVERY=20 OMEGA0=1e-3 OMEGA_MIN=1e-4 \
WARM=$1/cert_r$2.npz:1 WARM_EDGES=$1/edges_r$2 WARM_MU=$1/ckpt_r$2.npz CKPT=$O.ckpt.npz CKPT_EVERY=${CK:-300} EDGES=$O.edges SAVE=$O.cert.npz SKEL_TABLE=$3 $T/run.sh python3 search/strip_implicit_lp.py 1 >> $O.log 2>&1

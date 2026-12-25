#!/bin/bash
# ext.sh DIR ROUND CLASSES OUTDIR MAXIT ETA0: the table of a round of a loop on a larger window set CLASSES, started from the round's own point (WARM_GROW)
T=$(dirname $0); R=/scratch/maom_root/maom/$USER/gol-density/runs; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units/data; O=$4/r$2
NVFLAG= $T/run.sh python3 -c "import numpy as np; t=np.load('$1/split$2.npz')['tab']; np.savez('$O.id.npz', tab=t, old=np.arange(len(t)))"
EXT_CACHE_DIR=$R/extcache BASE_CLASSES=$D/$3.json SKEL_CLASSES=$D/Gplus_135_classes.json OMP_NUM_THREADS=6 TOL=5e-6 MAXIT=$5 DTYPE=f8 LOG2CAP=27 OMEGA0=1e-3 OMEGA_MIN=1e-4 LOG_EVERY=30 LIFT_STEPS=1 WARM_GROW=1 WARM_ETA=$6 \
  WARM=$1/cert_r$2.npz:1 WARM_EDGES=$1/edges_r$2 WARM_MU=$1/ckpt_r$2.npz SKEL_TABLE=$O.id.npz CKPT=$O.ckpt.npz CKPT_EVERY=600 EDGES=$O.edges SAVE=$O.cert.npz $T/run.sh python3 search/strip_implicit_lp.py 1 > $O.log 2>&1
echo "exit $?" >> $O.log

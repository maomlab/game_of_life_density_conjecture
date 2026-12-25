#!/bin/bash
# xcasc.sh DIR CLASSES DEPTH MAXIT: window set CLASSES (a file of hpc/units/data) with X's cascade (G+ plus 47) at DEPTH and D_6
T=$(dirname $0); O=$1/$2_d$3; R=/scratch/maom_root/maom/$USER/gol-density/runs; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units/data
EXT_CACHE_DIR=$R/extcache BASE_CLASSES=$D/$2.json SKEL_CLASSES=$D/Gplus_dualX47.json FORBID=6 TOL=1e-5 DTYPE=f8 LOG2CAP=27 OMP_NUM_THREADS=7 OMEGA0=1e-3 OMEGA_MIN=${OMEGA_MIN:-1e-4} \
  CKPT=$O.ckpt.npz CKPT_EVERY=900 LOG_EVERY=60 MAXIT=$4 SAVE=$O.cert.npz $T/run.sh python3 search/strip_implicit_lp.py $3 >> $O.log 2>&1
echo "exit $?" >> $O.log

#!/bin/bash
# seagpu.sh TABLE OUT MAXIT: the LP of a split table on G+'s windows alone
T=$(dirname $0); R=/scratch/maom_root/maom/$USER/gol-density/runs; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units/data
EXT_CACHE_DIR=$R/extcache BASE_CLASSES=$D/Gplus_135_classes.json SKEL_CLASSES=$D/Gplus_135_classes.json OMP_NUM_THREADS=3 TOL=5e-6 MAXIT=$3 DTYPE=f8 LOG2CAP=24 OMEGA0=1e-3 OMEGA_MIN=1e-4 LOG_EVERY=20 SKEL_TABLE=$1 SAVE=$2.npz \
  $T/run.sh python3 search/strip_implicit_lp.py 1 > $2.log 2>&1

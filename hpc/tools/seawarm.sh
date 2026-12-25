#!/bin/bash
# seawarm.sh ROUND MAXIT OMEGA_MIN: the table of a round of the loop on X, on G+'s windows alone, started from that round's own point
T=$(dirname $0); R=/scratch/maom_root/maom/$USER/gol-density/runs; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units/data; X=$R/local-weak-pruning/X47; O=$X/sea
EXT_CACHE_DIR=$R/extcache BASE_CLASSES=$D/Gplus_135_classes.json SKEL_CLASSES=$D/Gplus_135_classes.json OMP_NUM_THREADS=6 TOL=1e-6 MAXIT=$2 DTYPE=f8 LOG2CAP=24 OMEGA0=1e-3 OMEGA_MIN=$3 LOG_EVERY=20 LIFT_STEPS=0 \
  WARM=$X/cert_r$1.npz:1 WARM_EDGES=$X/edges_r$1 SKEL_TABLE=$O/id$1.npz CKPT=$O/w$1.ckpt.npz CKPT_EVERY=300 SAVE=$O/w$1.cert.npz $T/run.sh python3 search/strip_implicit_lp.py 1 > $O/w$1.log 2>&1

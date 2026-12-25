#!/bin/bash
# start.sh DIR CLASSFILE GROW SHARE MAXWORDS ROUNDS: round 0 on a window set, then mix.sh
T=$(dirname $0); O=$1; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units/data; R=/scratch/maom_root/maom/$USER/gol-density/runs; export BC=$D/$2
[ -f $O/cert_r0.npz ] || EXT_CACHE_DIR=$R/extcache BASE_CLASSES=$BC SKEL_CLASSES=$D/Gplus_135_classes.json OMP_NUM_THREADS=6 TOL=${TOL:-1e-5} MAXIT=30000 DTYPE=f8 LOG2CAP=24 LOG_EVERY=60 OMEGA0=1e-3 OMEGA_MIN=1e-4 CKPT=$O/ckpt_r0.npz CKPT_EVERY=100000 EDGES=$O/edges_r0 SAVE=$O/cert_r0.npz SKEL_TABLE=$O/split0.npz $T/run.sh python3 search/strip_implicit_lp.py 1 2>&1 | sed -u "s/^/r0: /" >> $O/log.txt
exec $T/mix.sh $O $3 $4 $5 $6

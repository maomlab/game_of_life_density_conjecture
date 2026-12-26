#!/bin/bash
# timeloop2.sh NAME [ROUNDS]: the all-period loop (p2*: period 2) from the seed of timeloop.sh with memory only where the dual asks for it: no letters for every state, smaller steps, optional merging (2026-12-26)
cd /nfs/turbo/umms-maom/opt/game_of_life_density_conjecture; R=/scratch/maom_root/maom/$USER/gol-density/runs; O=$R/gl-time/$1; D=$PWD/hpc/units/data; k=all; [[ $1 = p2* ]] && k=p2; mkdir -p $O
[ $k = all ] && export ALL_PERIODS=1
[ -e $O/seed ] || ln -s ${SEED:-$R/gl-time/$k/seed} $O/seed
exec env STOP_SOLVE=$O/stop_solve GPU_LOCK=$R/gpu.lock FAST=1 NVFLAG=--nv EXT_CACHE_DIR=$R/extcache BASE_CLASSES=$D/all_admissible_3103.json SKEL_CLASSES=$D/Gplus_135_classes.json LSCHED=${LSCHED:-0:0} GROW=${GROW:-0.25} SHARE=0.35 MAXWORDS=0 MAXROWS=${MAXROWS:-1e8} MERGE=${MERGE:-0} \
  ETA_STOP=-1 TOL=${TOL:-1e-5} MAXIT=${MAXIT:-20000} DTYPE=f8 LOG2CAP=27 LOG_EVERY=60 CKPT_EVERY=1200 OMEGA0=1e-3 OMEGA_MIN=3e-5 LIFT_STEPS=8 OMP_NUM_THREADS=2 hpc/tools/run.sh python3 search/strip_letter_loop.py $O/loop $O/seed ${2:-25} >> $O/log.txt 2>&1

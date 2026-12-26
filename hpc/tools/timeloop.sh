#!/bin/bash
# run.sh all|p2 [ROUNDS]: the growth loop from the automaton of the last 3 letters, without forbidden words: pairs (x, F(x)) for all periods, or period 2 as the control with the same settings (2026-12-26)
cd /nfs/turbo/umms-maom/opt/game_of_life_density_conjecture; R=/scratch/maom_root/maom/$USER/gol-density/runs; O=$R/gl-time/$1; D=$PWD/hpc/units/data
[ "$1" = all ] && export ALL_PERIODS=1
exec env STOP_SOLVE=$O/stop_solve GPU_LOCK=$R/gpu.lock FAST=1 NVFLAG=--nv EXT_CACHE_DIR=$R/extcache BASE_CLASSES=$D/all_admissible_3103.json SKEL_CLASSES=$D/Gplus_135_classes.json LSCHED=${LSCHED:-0:4} GROW=${GROW:-0.6} SHARE=0.35 MAXWORDS=0 MAXROWS=${MAXROWS:-2e8} \
  ETA_STOP=-1 TOL=1.5e-5 MAXIT=${MAXIT:-14000} DTYPE=f8 LOG2CAP=27 LOG_EVERY=60 CKPT_EVERY=1200 OMEGA0=1e-3 OMEGA_MIN=3e-5 LIFT_STEPS=8 OMP_NUM_THREADS=2 KEEP_ALL=1 hpc/tools/run.sh python3 search/strip_letter_loop.py $O/loop $O/seed ${2:-12} >> $O/log.txt 2>&1

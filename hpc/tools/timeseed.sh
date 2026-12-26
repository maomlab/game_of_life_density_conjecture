#!/bin/bash
# timeseed.sh TABLE NAME [FROM]: one all-period solve on a period-2 table (total, no forbidden words), 12 times its rows; FROM: point NAME of an earlier one to start from (2026-12-26)
cd /nfs/turbo/umms-maom/opt/game_of_life_density_conjecture; R=/scratch/maom_root/maom/$USER/gol-density/runs; O=$R/gl-time/seedp2; D=$PWD/hpc/units/data; mkdir -p $O; n=$2
export ALL_PERIODS=1 FAST=1 NVFLAG=--nv BASE_CLASSES=$D/all_admissible_3103.json SKEL_CLASSES=$D/Gplus_135_classes.json SKEL_TABLE=$1 EDGES=$O/edges$n LOG2CAP=27 OMP_NUM_THREADS=2
[ -e $O/edges$n.done ] || EDGES_ONLY=1 hpc/tools/run.sh python3 search/strip_implicit_lp.py 1 > $O/edges$n.log 2>&1
exec 9>>$R/gpu.lock; flock 9
[ -n "$3" ] && export WARM=$O/cert$3.npz:1 WARM_EDGES=$O/edges$3 WARM_MU=$O/ckpt$3.npz LIFT_STEPS=${LIFT_STEPS:-8}
exec env TOL=${TOL:-1e-5} MAXIT=${MAXIT:-20000} DTYPE=f8 LOG_EVERY=30 CKPT_EVERY=1200 OMEGA0=1e-3 OMEGA_MIN=3e-5 CKPT=$O/ckpt$n.npz SAVE=$O/cert$n.npz hpc/tools/run.sh python3 search/strip_implicit_lp.py 1 >> $O/solve$n.log 2>&1

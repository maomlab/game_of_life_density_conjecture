#!/bin/bash
# timebound.sh ROUND [all|p2|name of a loop of timeloop2.sh]: an exact bound from a round of hpc/tools/timeloop.sh (integers, every edge orbit), and the independent check of it (2026-12-26)
cd /nfs/turbo/umms-maom/opt/game_of_life_density_conjecture; k=${2:-all}; L=/scratch/maom_root/maom/$USER/gol-density/runs/gl-time/$k/loop; O=$L/../bound$1; D=$PWD/hpc/units/data; mkdir -p $O
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2} BASE_CLASSES=$D/all_admissible_3103.json SKEL_CLASSES=$D/Gplus_135_classes.json SKEL_TABLE=$L/split$1.npz
[[ $k = p2* ]] || export ALL_PERIODS=1      # the coupling in time on 3 x w blocks is taken from the point (field theta)
EDGES=$L/edges_r$1 STEP=${STEP:-1e-5} MAXSW=${MAXSW:-400} RISE=${RISE:-20000000} EDGES_DIR=$O OUT=$O/exact.npz XD_OUT=$O/exact.bound.npz hpc/tools/run.sh python3 search/strip_implicit_cert.py 1 $L/cert_r$1.npz > $O/exact.log 2>&1
s=$?; echo "exact exit $s" >> $O/exact.log; [ $s = 0 ] || exit $s
TMPDIR=$O hpc/tools/run.sh python3 search/strip_bf_implicit.py - $O/exact.bound.npz 3000 > $O/check.log 2>&1; echo "check exit $?" >> $O/check.log

#!/bin/bash
# leanform.sh ROUND : Lean-form exact bound + independent check of unit 260's round ROUND, in this session
set -e
r=$1; SP=$(dirname $0); R=/scratch/maom_root/maom/$USER/gol-density/runs; U=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units
L=$R/strip-split-grow12; T=$R/tables; O=$R/keep/g12r${r}; mkdir -p $O
export EXT_CACHE_DIR=$R/extcache OMP_NUM_THREADS=9
[ -f $T/g12r${r}_split.npz ] || $SP/run.sh python3 search/strip_table_split.py $L/split$r.npz $L/cert_r$r.npz 6 $T/g12r${r}_split.npz $T/g12r${r}_cert.npz
echo "== exact"; date
BASE_CLASSES=$U/data/all_admissible_3103.json SKEL_CLASSES=$U/data/Gplus_135_classes.json FORBID=6 FORBID_SPLIT=1 SKEL_TABLE=$T/g12r${r}_split.npz LOG2CAP=28 EDGES=$O/edges LOG2Q=${LOG2Q:-23} STEP=8e-6 MAXSW=1000 OUT=$O/exact.npz XD_OUT=$O/bound.npz \
 $SP/run.sh python3 search/strip_implicit_cert.py 1 $T/g12r${r}_cert.npz
echo "== check"; date
SKEL_TABLE=$T/g12r${r}_split.npz $SP/run.sh python3 search/strip_bf_implicit.py - $O/bound.npz 5000
date

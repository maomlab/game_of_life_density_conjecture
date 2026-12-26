#!/bin/bash
# exbound.sh TABLE EDGES CERT OUT CLASSES THREADS: exact upper bound on the value of a table, from a saved point (search/strip_implicit_cert.py); FORBID=w: the D_w under the table (only a label for the checker)
T=$(dirname $0); R=/scratch/maom_root/maom/$USER/gol-density/runs; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units/data
EXT_CACHE_DIR=$R/extcache OMP_NUM_THREADS=$6 BASE_CLASSES=$D/$5.json SKEL_CLASSES=$D/Gplus_135_classes.json FORBID=${FORBID:-6} SKEL_TABLE=$1 EDGES=$2 LOG2CAP=26 LOG2Q=26 STEP=4e-6 MAXSW=1500 OUT=$4.exact.npz XD_OUT=$4.bound.npz $T/run.sh python3 search/strip_implicit_cert.py 1 $3 > $4.exact.log 2>&1
grep "^EXACT" $4.exact.log

#!/bin/bash
# mloop.sh DIR TABLE0 WARMDIR WARMROUND MIRROR3 GROW ROUNDS THREADS: split loop on X from an explicit table, every solve with the mirror coupling of strips (0: without); CPUs
T=$(dirname $0); O=$1; R=/scratch/maom_root/maom/$USER/gol-density/runs; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units/data; mkdir -p $O
export MIRROR3=$5 EXT_CACHE_DIR=$R/extcache BASE_CLASSES=$D/${CLASSES:-Gplus_dualX47}.json SKEL_CLASSES=$D/Gplus_135_classes.json OMP_NUM_THREADS=$8 TOL=${TOL:-1e-5} MAXIT=${MAXIT:-6000} DTYPE=f8 LOG2CAP=24 LOG_EVERY=20 OMEGA0=1e-3 OMEGA_MIN=1e-4
[ -f $O/split0.npz ] || cp $2 $O/split0.npz
for r in $(seq 0 $7); do
  [ -f $O/cert_r$r.npz ] && continue
  [ -f $O/stop ] && exit 0
  if [ $r = 0 ]; then w="WARM=$3/cert_r$4.npz:1 WARM_EDGES=$3/edges_r$4 WARM_MU=$3/ckpt_r$4.npz"; else q=$((r-1))
    $T/run.sh python3 search/strip_split.py $O/edges_r$q $O/ckpt_r$q.npz $O/split$r.npz 1000000 0.99 $6 2>&1 | grep -E "flip defect|splitting" | sed -u "s/^/r$r split: /" >> $O/log.txt
    w="WARM=$O/cert_r$q.npz:1 WARM_EDGES=$O/edges_r$q WARM_MU=$O/ckpt_r$q.npz"; fi
  env $w CKPT=$O/ckpt_r$r.npz CKPT_EVERY=100000 EDGES=$O/edges_r$r SAVE=$O/cert_r$r.npz SKEL_TABLE=$O/split$r.npz $T/run.sh python3 search/strip_implicit_lp.py 1 2>&1 | sed -u "s/^/r$r: /" >> $O/log.txt
  [ -f $O/cert_r$r.npz ] || { echo "solve $r failed" >> $O/log.txt; exit 1; }
done

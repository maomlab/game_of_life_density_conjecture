#!/bin/bash
# wloop.sh NAME BASE_TABLE GROW ROUNDS THREADS [TOL] [MAXIT]: split loop on all windows from an explicit base table, on CPUs; resumes
SP=$(dirname $0); R=/scratch/maom_root/maom/$USER/gol-density/runs; O=$R/local-weak-pruning/$1; mkdir -p $O; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units/data
export EXT_CACHE_DIR=$R/extcache BASE_CLASSES=${BC:-$D/all_admissible_3103.json} SKEL_CLASSES=$D/Gplus_135_classes.json OMP_NUM_THREADS=$5 TOL=${6:-3e-5} MAXIT=${7:-12000} DTYPE=f8 LOG2CAP=26 LOG_EVERY=30 OMEGA0=1e-3 OMEGA_MIN=1e-4
[ -f $O/split0.npz ] || cp $2 $O/split0.npz
for r in $(seq 0 $4); do
  [ -f $O/cert_r$r.npz ] && continue
  w=""; if [ $r -gt 0 ]; then q=$((r-1))
    [ -f $O/split$r.npz ] || $SP/run.sh python3 search/strip_split.py $O/edges_r$q $O/ckpt_r$q.npz $O/split$r.npz 1000000 0.99 $3 2>&1 | grep -E "flip defect|splitting|wrote" | sed -u "s/^/r$r split: /" >> $O/log.txt
    [ -f $O/split$r.npz ] || { echo "split $r failed" >> $O/log.txt; exit 1; }
    w="WARM=$O/cert_r$q.npz:1 WARM_EDGES=$O/edges_r$q WARM_MU=$O/ckpt_r$q.npz"; fi
  env $w CKPT=$O/ckpt_r$r.npz CKPT_EVERY=100000 EDGES=$O/edges_r$r SAVE=$O/cert_r$r.npz SKEL_TABLE=$O/split$r.npz $SP/run.sh python3 search/strip_implicit_lp.py 1 2>&1 | sed -u "s/^/r$r: /" >> $O/log.txt
  [ -f $O/cert_r$r.npz ] || { echo "solve $r failed" >> $O/log.txt; exit 1; }
done
echo finished >> $O/log.txt

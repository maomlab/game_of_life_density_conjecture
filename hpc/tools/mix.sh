#!/bin/bash
# mix.sh DIR GROW SHARE MAXWORDS ROUNDS: rounds of (split + forbidden words from the dual + solve) on the GPU, from DIR/{split0,cert_r0,ckpt_r0}.npz, edges_r0.*
T=$(dirname $0); O=$1; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units/data; R=/scratch/maom_root/maom/$USER/gol-density/runs
export EXT_CACHE_DIR=$R/extcache BASE_CLASSES=${BC:-$D/all_admissible_3103.json} SKEL_CLASSES=$D/Gplus_135_classes.json OMP_NUM_THREADS=${THR:-6} TOL=${TOL:-1e-5} MAXIT=${MAXIT:-30000} DTYPE=f8 LOG2CAP=${LOG2CAP:-26} LOG_EVERY=60 OMEGA0=1e-3 OMEGA_MIN=${OMEGA_MIN:-1e-4} LIFT_STEPS=20
for r in $(seq 1 $5); do
  [ -f $O/cert_r$r.npz ] && continue
  [ -f $O/stop ] && { echo "stopped by file" >> $O/log.txt; exit 0; }
  q=$((r-1)); E=$O/edges_r$q
  $T/run.sh python3 search/strip_split.py $E $O/ckpt_r$q.npz $O/s$r.npz 1000000 0.99 $2 2>&1 | grep -E "flip defect|splitting" | sed "s/^/r$r split: /" >> $O/log.txt
  $T/run.sh python3 $T/mu.py $O/ckpt_r$q.npz $O/mu.bin
  SINGULARITYENV_WORDS=$O/words$r.txt $T/run.sh bin/orbit_sample $E $O/mu.bin $r 100 ${WALKS:-40000 8000 400} 2>&1 | cut -c1-110 | sed "s/^/r$r words: /" >> $O/log.txt
  rm -f $O/mu.bin
  $T/run.sh python3 search/strip_words.py $O/s$r.npz $O/words$r.txt $O/split$r.npz $3 $4 2>&1 | sed "s/^/r$r words: /" >> $O/log.txt
  WARM=$O/cert_r$q.npz:1 WARM_EDGES=$E WARM_MU=$O/ckpt_r$q.npz CKPT=$O/ckpt_r$r.npz CKPT_EVERY=100000 EDGES=$O/edges_r$r SAVE=$O/cert_r$r.npz SKEL_TABLE=$O/split$r.npz \
    $T/run.sh python3 search/strip_implicit_lp.py 1 2>&1 | sed -u "s/^/r$r: /" >> $O/log.txt
  [ -f $O/cert_r$r.npz ] || { echo "solve $r failed" >> $O/log.txt; exit 1; }
done
echo finished >> $O/log.txt

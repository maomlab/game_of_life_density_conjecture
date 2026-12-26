#!/bin/bash
# mixl.sh DIR CLASSES GROW SHARE MAXWORDS ROUNDS: mix.sh with letter memory inside the loop. Every split also gives the states the last n letters,
# (LETTER_SHARE=x: only the states that carry the share x of the dual's mass)
# n by the rows of the round before: LSCHED="rows:n rows:n ..." (ascending; default 0:3 400000:4 3000000:5 15000000:6). Starts from the D_4 base problem.
T=$(cd $(dirname $0) && pwd); O=$1; D=$T/../units/data; R=/scratch/maom_root/maom/$USER/gol-density/runs; mkdir -p $O $R/extcache
export EXT_CACHE_DIR=$R/extcache BASE_CLASSES=$(realpath $D/$2.json) SKEL_CLASSES=$(realpath $D/Gplus_135_classes.json) OMP_NUM_THREADS=${THR:-5} TOL=${TOL:-1e-5} MAXIT=${MAXIT:-30000} DTYPE=f8 LOG2CAP=${LOG2CAP:-26} LOG_EVERY=60 OMEGA0=1e-3 OMEGA_MIN=${OMEGA_MIN:-1e-4} LIFT_STEPS=${LIFT_STEPS:-8}
solve() { CKPT=$O/ckpt_r$1.npz CKPT_EVERY=100000 EDGES=$O/edges_r$1 SAVE=$O/cert_r$1.npz $T/run.sh python3 search/strip_implicit_lp.py 1 2>&1 | sed -u "s/^/r$1: /" >> $O/log.txt; }
if [ ! -f $O/split0.npz ]; then FORBID=4 NVFLAG= $T/run.sh python3 -c "
import sys; sys.path.insert(0, 'search')
import os, numpy as np, strip_implicit_lp as L
t = L.skeleton(L.read_classes(os.environ['BASE_CLASSES']), 1); np.savez('$O/split0.npz', tab=t, old=np.arange(len(t))); print(len(t), 'states')" >> $O/log.txt 2>&1; fi
[ -f $O/cert_r0.npz ] || SKEL_TABLE=$O/split0.npz solve 0
for r in $(seq 1 $6); do
  [ -f $O/cert_r$r.npz ] && continue
  [ -f $O/stop ] && { echo "stopped by file" >> $O/log.txt; exit 0; }
  q=$((r-1)); E=$O/edges_r$q; ne=$(od -An -t d8 -j 8 -N 8 $E.meta | tr -d ' '); n=0
  for x in ${LSCHED:-0:3 400000:4 3000000:5 15000000:6}; do [ $ne -ge ${x%:*} ] && n=${x#*:}; done
  echo "r$r: LETTERS $n after $ne rows, $(date +%T)" >> $O/log.txt
  LETTERS=$n $T/run.sh python3 search/strip_split.py $E $O/ckpt_r$q.npz $O/s$r.npz 1000000 0.99 $3 2>&1 | grep -E "flip defect|splitting|LETTER|Error" | sed "s/^/r$r split: /" >> $O/log.txt
  $T/run.sh python3 $T/mu.py $O/ckpt_r$q.npz $O/mu.bin
  SINGULARITYENV_WORDS=$O/words$r.txt $T/run.sh bin/orbit_sample $E $O/mu.bin $r 100 ${WALKS:-40000 8000 400} 2>&1 | cut -c1-110 | sed "s/^/r$r words: /" >> $O/log.txt
  $T/run.sh python3 search/strip_words.py $O/s$r.npz $O/words$r.txt $O/split$r.npz $4 $5 2>&1 | sed "s/^/r$r words: /" >> $O/log.txt
  WARM=$O/cert_r$q.npz:1 WARM_EDGES=$E WARM_MU=$O/ckpt_r$q.npz SKEL_TABLE=$O/split$r.npz solve $r
  [ -f $O/cert_r$r.npz ] || { echo "solve $r failed" >> $O/log.txt; exit 1; }
done
echo finished >> $O/log.txt

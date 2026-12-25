#!/bin/bash
# x47d4.sh DIR OMEGA: unit 239 (X = G+ plus 47 classes, X's own cascade at depth 4, D_6) continued from its checkpoint, copied to DIR with step weight OMEGA
T=$(dirname $0); O=$1; R=/scratch/maom_root/maom/$USER/gol-density/runs; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units/data
[ -f $O/ckpt.npz ] || NVFLAG= $T/run.sh python3 - $R/strip-implicit-X47-d4/ckpt_X47-XXXX.npz $O/ckpt.npz $2 <<'PY' >> $O/log.txt 2>&1
import sys, numpy as np
z = dict(np.load(sys.argv[1])); print('checkpoint: iteration', int(z['iterations']), 'omega', float(z['omega']), 'kkt', float(z['kkt']), '-> omega', sys.argv[3], flush=True)
z['omega'] = np.float64(sys.argv[3]); np.savez(sys.argv[2], **z)
PY
EXT_CACHE_DIR=$R/extcache BASE_CLASSES=$D/Gplus_dualX47.json SKEL_CLASSES=$D/Gplus_dualX47.json FORBID=6 TOL=1e-6 DTYPE=f8 LOG2CAP=28 OMP_NUM_THREADS=7 \
  CKPT=$O/ckpt.npz CKPT_EVERY=900 LOG_EVERY=60 OMEGA_MIN=$2 MAXIT=400000 EDGES=$O/edges SAVE=$O/cert.npz $T/run.sh python3 search/strip_implicit_lp.py 4 >> $O/log.txt 2>&1
echo "exit $?" >> $O/log.txt

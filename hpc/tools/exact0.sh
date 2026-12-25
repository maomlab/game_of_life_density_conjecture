#!/bin/bash
# exact0.sh DIR ROUND CLASSES: exact eta = 0 certificate (centre LP + rounding on the tight rows) on the windows CLASSES with the table DIR/splitROUND.npz
T=$(dirname $0); O=$1/exact$2; R=/scratch/maom_root/maom/$USER/gol-density/runs; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture; mkdir -p $O
NVFLAG= $T/run.sh python3 -c "import numpy as np; np.save('$O/table.npy', np.load('$1/split$2.npz')['tab'].astype(np.int32))"
env -u FORBID BASE_CLASSES=$D/hpc/units/data/$3.json BASE_CERT=$D/results/local/S69_depth4_exact_certificate.npz SKEL_TABLE=$O/table.npy FALLBACK=center SKIP_RESTRICTED=1 SKIP_CARRY=1 SCC_ONLY=1 SYM=1 \
  EPS3=1 EPS3_EPS=1e-4 EPS3_THETA=100 EPS3_N1=8192 EPS3_STOP_SLACK=0.02 LEAN_FOLD=1 COUPLE_C=1 DEPTH=4 OMP_NUM_THREADS=7 PYTHONUNBUFFERED=1 $T/run.sh python3 search/strip_group_cert.py $O/cert.npz "" > $O/log.txt 2>&1
echo "exit $?" >> $O/log.txt

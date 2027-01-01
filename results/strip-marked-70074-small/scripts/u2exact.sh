#!/bin/bash
cd /nfs/turbo/umms-maom/opt/game_of_life_density_conjecture; R=/scratch/maom_root/maom/maom/gol-density/runs; D=$R/marked-u2-step12
env OMP_NUM_THREADS=5 TIME_WIDTH=-5 LOG2CAP=28 CHECK_LOG2CAP=30 STORE=1 ROWGEN=1 ETA_STOP=5e-5 BOUND=0 OMEGA_MIN=1e-6 LOG_EVERY=60 NVFLAG=--nv flock $R/gpu.lock hpc/tools/run.sh python3 -u $R/session-scripts/u2exact.py $R/gl-marks/small/ladder/u2_step12/g4 $D/x >> $D/log.txt 2>&1; echo "exit $?"

#!/bin/bash
# u2small.sh NAME GROW ROUNDS: 70 074 windows from the table of ladder/u2 (186e6 rows, ties on four columns), in small steps with long solves (2027-01-01); goes on where it stopped
cd /nfs/turbo/umms-maom/opt/game_of_life_density_conjecture; R=/scratch/maom_root/maom/maom/gol-density/runs; S=$R/gl-marks/small; D=$S/ladder/$1; mkdir -p $D; rm -f $D/stop
if [ ! -e $D/p0.npz ]; then for e in blk c deg dst key last meta tab table.npz wl; do cp -L $S/ladder/u2/g0.$e $D/g0.$e; done; touch $D/g0.built; cp -L $S/ladder/u2/p0.npz $D/p0.npz; fi
export NVFLAG=--nv OMP_NUM_THREADS=5 GPU_LOCK=$R/gpu.lock PRUNE=1 GROW=$2 MERGE=0.25 MERGE_MOST=0.25 MOST=0.1 MAXROWS=1.5e9 LOG2CAP=28 TIME_WIDTH=-5 RANK=mass TOL=1e-7 OMEGA_MIN=1e-6 LOG_EVERY=60 ETA_STOP=5e-6
export ROWGEN=1 LOOKS=0 STEPS="8000 10000 12000" THETA=0.1 BOTH=40 STALL=4 MOVES="0.05 0.03 0.03"
exec nice hpc/tools/run.sh python3 -u search/marked_loop.py $D ${SET:?} $D/g0.table.npz $3 >> $D/out.log 2>&1

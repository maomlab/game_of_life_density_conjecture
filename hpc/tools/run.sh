#!/bin/bash
# run a command inside the compute container with the checkout's code
R=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture
RUNS=/scratch/maom_root/maom/$USER/gol-density/runs
source /etc/profile.d/modules.sh 2>/dev/null || source /etc/profile 2>/dev/null; module load singularity >/dev/null 2>&1
cd $R
exec singularity exec --bind $R:$R --bind /nfs/turbo/umms-maom:/nfs/turbo/umms-maom --bind $RUNS:$RUNS --bind /tmp:/tmp --pwd $R --env PYTHONPATH=$R/src:$R/search,GOL_DENSITY_BIN=$R/csrc/bin,OMP_NUM_THREADS=${OMP_NUM_THREADS:-8},GOL_DENSITY_RUNS=$RUNS $NVFLAG hpc/container/gol-density_0.5.0.sif "$@"

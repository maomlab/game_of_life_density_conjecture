#!/bin/bash
# splitting on G+ alone (known: 0 at depth 4), then more rounds on X from round 45
R=/scratch/maom_root/maom/$USER/gol-density/runs; T=$R/keep/tools; L=$R/local-weak-pruning; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units/data
S="srun --jobid=28391878 --overlap --cpu-bind=none --mem=60G -n1 -c7 --gres=gpu:h200:1 env NVFLAG=--nv LOG2CAP=26"
$S TOL=2e-6 MAXIT=40000 $T/start.sh $L/Gplus Gplus_135_classes.json 0.25 0.35 80 ${1:-40}; echo "$(date) G+ ended"
rm -f $L/X47/stop; $S BC=$D/Gplus_dualX47.json TOL=5e-6 MAXIT=40000 $T/mix.sh $L/X47 0.25 0.35 80 70; echo "$(date) X ended"

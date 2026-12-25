#!/bin/bash
# after the solve of round 63 on the larger set: 3 % steps on all windows from round 8 of the loop D4 (25 minutes at most), then the loop on X
R=/scratch/maom_root/maom/$USER/gol-density/runs; T=$R/keep/tools; L=$R/local-weak-pruning; X=$L/X47; D=/nfs/turbo/umms-maom/opt/game_of_life_density_conjecture/hpc/units/data
while ps -u $USER -o args= | grep -q "[/]bin/bash $T/ext.sh"; do sleep 2; done; echo "$(date) larger set done"
S="srun --jobid=28391878 --overlap --cpu-bind=none --mem=80G -n1 -c7 --gres=gpu:h200:1 env NVFLAG=--nv"
timeout 1500 $S $T/wloop2.sh D4g3 none 0.03 60 6 1e-5 20000; echo "$(date) small steps done"; sleep 5
rm -f $X/stop; $S LOG2CAP=26 BC=$D/Gplus_dualX47.json TOL=5e-6 MAXIT=20000 $T/mix.sh $X 0.03 0.35 80 90; echo "$(date) X loop ended"

#!/bin/sh
cd /Users/maom/opt/game_of_life_density_conjecture/search
python3 pk_delsarte.py 5 near 0.04 0.36 6 > logs/pk_delsarte_5_near.log 2>&1
python3 pk_delsarte.py 7 act 0.01 0.06 6 > logs/pk_delsarte_7_act.log 2>&1
python3 pk_delsarte.py 5 s1 0.1 1.7 6 > logs/pk_delsarte_5_s1.log 2>&1
python3 pk_delsarte.py 9 act 0.01 0.06 6 > logs/pk_delsarte_9_act.log 2>&1
echo DONE > logs/pk_delsarte_batch.done

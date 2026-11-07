#!/bin/bash
cd /Users/maom/opt/game_of_life_density_conjecture
export PATH=$HOME/.elan/bin:$PATH
while kill -0 39189 2>/dev/null; do sleep 20; done
echo "w=5 V: $(cat search/logs/laminated_build_5V.out | tail -2)"
for t in 1H 2H 3H 4H 1D 2D 3D 4D; do
  /usr/bin/time lake build GolDensity.Laminated$t > search/logs/laminated/small_$t.log 2>&1
  echo "$t: $(grep -E 'error|Build completed' search/logs/laminated/small_$t.log | tail -1)"
done
date
search/laminated_build.sh 6 V 64 2
date
echo QUEUE DONE

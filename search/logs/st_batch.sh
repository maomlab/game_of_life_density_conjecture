#!/bin/sh
cd /Users/maom/opt/game_of_life_density_conjecture/search
for a in -1 0 1; do for b in -1 0 1; do
  python3 st_export.py $a $b 1 3 3 ../GolDensity/Certs
done; done
for a in -2 -1 0 1 2; do for b in -2 -1 0 1 2; do
  if [ $((a % 2)) -ne 0 ] || [ $((b % 2)) -ne 0 ]; then
    python3 st_export.py $a $b 2 3 3 ../GolDensity/Certs
  fi
done; done
echo BATCH DONE

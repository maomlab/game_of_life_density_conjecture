#!/bin/sh
cd /Users/maom/opt/game_of_life_density_conjecture/search
for v in "1 3" "3 1" "1 -3" "3 -1"; do python3 gcert_export.py twist $v 1/2 ../GolDensity/Certs; done
for v in "2 2" "2 -2"; do python3 gcert_export.py twist $v 1/2 ../GolDensity/Certs 2; done
for v in "2 3" "3 2" "2 -3" "3 -2"; do python3 gcert_export.py twist $v 1/2 ../GolDensity/Certs 5; done

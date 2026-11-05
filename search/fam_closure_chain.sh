#!/bin/bash
# Closure test for translation families: build the core (fam_core_sym) and list the window codes on
# density-1/2 cycles relative to an allowed set (fam_tight).  usage: fam_closure_chain.sh TABLES THREADS A,B ...
cd "$(dirname "$0")"
TAB=$1; TH=$2; shift 2
for f in "$@"; do
  a=${f%,*}; b=${f#*,}
  [ -s logs/fam_core_$a$b.u64 ] || nice -n 5 ./fam_core_sym $a $b logs/fam_core_tables_33.bin logs/fam_core_$a$b.u64 16 $TH > logs/p2_family_core_$a$b.log 2>&1
  ./fam_tight $a $b logs/fam_core_$a$b.u64 $TAB logs/famtight/win_A1_$a$b.bin $TH >> logs/fam_tight_A1.log 2>&1
done
echo "chain done"

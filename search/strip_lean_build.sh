#!/bin/bash
# Build a block-split exported strip certificate, JOBS block modules at a time (each under
# /usr/bin/time -l so peak memory is logged), then the given top modules in order.
# usage: search/strip_lean_build.sh JOBS "MODULE_BLOCK_1 MODULE_BLOCK_2 ..." "TOP_1 TOP_2 ..."
# e.g.   search/strip_lean_build.sh 3 "$(echo GolDensity.StripS69d4Blk{0..17})" \
#            "GolDensity.StripS69d4Edges GolDensity.StripS69aSound GolDensity.StripS69d4Density"
# The top modules are built only if every block built: a top module would otherwise build all
# missing blocks at once (lake has no -j), about 8-15 GB each, which can exhaust memory.
JOBS=$1; BLOCKS=$2; TOPS=$3
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
mkdir -p search/logs/strip_build
if [ "$1" = "--one" ]; then
  m=$2; log=search/logs/strip_build/$m.log
  /usr/bin/time -l nice -n 10 lake build "$m" > "$log" 2>&1
  echo "$m done: $(grep -c 'error:' "$log") errors, $(grep 'maximum resident' "$log" | awk '{printf "%.1f GB", $1/1e9}') peak, $(date +%H:%M)"
  exit 0
fi
printf '%s\n' $BLOCKS | xargs -n 1 -P "$JOBS" "$0" --one
for m in $BLOCKS; do
  if ! grep -q 'Build completed' "search/logs/strip_build/$m.log"; then
    echo "block $m did not build; not building the top modules"; exit 1
  fi
done
for m in $TOPS; do
  /usr/bin/time -l lake build "$m" > "search/logs/strip_build/$m.log" 2>&1
  echo "$m: $(grep -E 'error:|Build completed' "search/logs/strip_build/$m.log" | tail -1)"
done

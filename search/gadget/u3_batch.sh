#!/bin/bash
# U3 batch: strip transfer graphs for widths 1..WMAX and a matrix of backgrounds and walls.
# usage (from search/gadget): ./u3_batch.sh WMAX > ../logs/gadget/strip_wire.log
W=${1:-6}
ws=$(seq 2 $W | tr '\n' ' ')
run() { echo "=== bottom $1, top $2"; python3 strip_wire.py 1 "$1" "$2" $ws; }
run dead dead
run vstripes:0,0 vstripes:0,0            # across the stripes, stripes continue
run vstripes:0,0 vstripes:1,0            # across the stripes, shifted by one column (dislocation)
for oy in 0 1; do
  for w in 1 $ws; do                     # along the stripes: continue (same parity) or shift
    same=$(( (w + oy) % 2 )); shift=$(( (w + oy + 1) % 2 ))
    echo "=== hstripes bottom oy=$oy, width $w: continue / shifted"
    python3 strip_wire.py $w hstripes:0,$oy hstripes:0,$same | tail -n +1
    python3 strip_wire.py $w hstripes:0,$oy hstripes:0,$shift | tail -n +1
  done
done
run dead vstripes:0,0                    # edges of a stripe region
run dead hstripes:0,0
run dead hstripes:0,1

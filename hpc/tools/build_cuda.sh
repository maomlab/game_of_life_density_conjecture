#!/bin/bash
# build_cuda.sh [implicit_rows|marked_rows] [70 80 90 120]: bin/lib{NAME}.so (the lean LP sweeps of search/strip_fast_lp.py and search/marked_lp.py) with the cluster's CUDA module; code for V100 (70), A40/A100 (80), H200 (90) and RTX PRO 6000 (120: Blackwell)
cd $(dirname $0)/../..; command -v nvcc > /dev/null || { source $LMOD_PKG/init/bash 2>/dev/null || source /etc/profile; module load cuda/12.8.1; }
n=${1:-implicit_rows}; shift; a=(); for x in ${@:-70 80 90 120}; do a+=(-gencode arch=compute_$x,code=sm_$x); done
mkdir -p bin; nvcc -O3 -std=c++17 --shared -Xcompiler -fPIC "${a[@]}" -o bin/lib$n.so.tmp csrc/$n.cu && mv bin/lib$n.so.tmp bin/lib$n.so && ls -la bin/lib$n.so

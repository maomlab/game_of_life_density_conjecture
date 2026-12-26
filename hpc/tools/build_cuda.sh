#!/bin/bash
# build_cuda.sh: bin/libimplicit_rows.so (the lean LP sweep, search/strip_fast_lp.py) with the cluster's CUDA module; code for V100 and H200
cd $(dirname $0)/../..; command -v nvcc > /dev/null || { source $LMOD_PKG/init/bash 2>/dev/null || source /etc/profile; module load cuda/12.3.0; }
mkdir -p bin; nvcc -O3 -std=c++17 --shared -Xcompiler -fPIC -gencode arch=compute_70,code=sm_70 -gencode arch=compute_90,code=sm_90 -o bin/libimplicit_rows.so.tmp csrc/implicit_rows.cu && mv bin/libimplicit_rows.so.tmp bin/libimplicit_rows.so && ls -la bin/libimplicit_rows.so

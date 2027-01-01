/* csrc/marked_lists.cu with vertex numbers of 32 bits without a sign (bin/libmarked_wide.so; search/marked_work.py takes it from 2^31 vertices on, or with WIDE=1), 2026-12-31.
   build: hpc/tools/build_cuda.sh marked_wide */
#define WIDE
#include "marked_lists.cu"

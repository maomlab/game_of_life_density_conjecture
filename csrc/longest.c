/* Longest walks by sweeps, for search/marked_time_graph.py: h[v] = max(h[v], max over its rows of h[dst] + c).  Rows sorted by source, first[n + 1].  In place (newer values are used at once).
   Returns the number of sweeps until nothing rises by more than tol, or -1 after `most` sweeps or once a value passes `cap` (a cycle of positive weight, or not settled).
   build: gcc -O3 -march=native -fopenmp -shared -fPIC -o bin/liblongest.so csrc/longest.c */
#include <stdint.h>
int64_t longest(int64_t n, const int64_t *first, const int32_t *dst, const double *c, double *h, int64_t most, double tol, double cap) {
    for (int64_t s = 1; s <= most; s++) {
        double rise = 0, top = 0;
#pragma omp parallel for schedule(dynamic, 8192) reduction(max:rise, top)
        for (int64_t v = 0; v < n; v++) {
            double x = h[v]; const double old = x;
            for (int64_t e = first[v]; e < first[v + 1]; e++) { const double y = h[dst[e]] + c[e]; if (y > x) x = y; }
            if (x > old) { h[v] = x; if (x - old > rise) rise = x - old; }
            if (x > top) top = x;
        }
        if (rise <= tol) return s;
        if (top > cap) return -1;
    }
    return -1;
}

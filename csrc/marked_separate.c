/* separate() of search/strip_split.py for 64 letters, state by state on all cores (2026-12-30).  In numpy it was one core over arrays of 64 doubles an entry, 24 times from the first entry to the last: of a split of
   unit 302 (1.2e6 states, 7.9e6 contexts) about 800 s.  Here the entries of a state are together and all rounds of a state are done before the next one.
   D: m x 64 entry vectors, k: their states (0 .. n-1), at/of: the entries sorted by state, entries of state s are of[at[s]] .. of[at[s + 1] - 1], rising; own: states that are their own flip, whose sigma is made
   odd (sign -1) or even (sign 1) under gf; val[m] = <sigma, D> of the best sigma of the state, best[n] = the mass it separates.  A heuristic: nothing depends on it but which states are split.
   gcc -O3 -march=x86-64-v3 -fopenmp -shared -fPIC (marked_graph.library) */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define EPS 1e-15
static inline double sg(double x) { return (x > 0) - (x < 0); }
static void sym(double *s, int own, int sign, const int32_t *gf) {           /* sigma of a state that is its own flip */
    if (!own) return;
    double t[64]; for (int g = 0; g < 64; g++) t[g] = (s[g] + sign * s[gf[g]]) / 2;
    memcpy(s, t, sizeof t);
}
int separate(const double *D, const int64_t *at, const int64_t *of, int64_t n, const uint8_t *own, int sign, const int32_t *gf, int rounds, double *val, double *best) {
    int64_t most = 0; for (int64_t s = 0; s < n; s++) if (at[s + 1] - at[s] > most) most = at[s + 1] - at[s];
    int bad = 0;
#pragma omp parallel reduction(+:bad)
    {
        double *x = malloc(8 * (size_t)(most + 1)), *E = aligned_alloc(64, 512 * (size_t)(most + 1)); if (!x || !E) bad = 1;
#pragma omp for schedule(dynamic, 256)
        for (int64_t s = 0; s < n; s++) {
            const int64_t m = at[s + 1] - at[s]; const int64_t *o = of + at[s]; best[s] = 0;
            if (bad || !m) continue;
            double lead[64] = {0}, top = -1; int64_t big = 0;
            for (int64_t j = 0; j < m; j++) {
                const double *d = memcpy(E + 64 * j, D + 64 * o[j], 512); double t = 0;
                for (int g = 0; g < 64; g++) { lead[g] += fabs(d[g]); t += fabs(d[g]); }
                if (t >= top) { top = t; big = j; }
                val[o[j]] = 0;
            }
            int l = 0; for (int g = 1; g < 64; g++) if (lead[g] > lead[l]) l = g;
            for (int start = 0; start < 2; start++) {
                double sig[64], A[64], B[64] = {0}; for (int g = 0; g < 64; g++) sig[g] = start ? g == l : sg(E[64 * big + g]);
                sym(sig, own[s], sign, gf);
                for (int r = 0; r < rounds; r++) {
                    memset(A, 0, sizeof A);
                    for (int64_t j = 0; j < m; j++) {
                        const double *d = E + 64 * j; double t = 0; for (int g = 0; g < 64; g++) t += sig[g] * d[g];
                        x[j] = t; if (t > EPS) for (int g = 0; g < 64; g++) A[g] += d[g];
                    }
                    for (int g = 0; g < 64; g++) sig[g] = fabs(A[g]) > EPS ? sg(A[g]) : 0;
                    sym(sig, own[s], sign, gf);                                  /* halves and ones: no rounding is needed before the sign */
                    for (int g = 0; g < 64; g++) sig[g] = sg(sig[g]);
                }
                for (int64_t j = 0; j < m; j++) if (x[j] < -EPS) for (int g = 0; g < 64; g++) B[g] += E[64 * j + g];
                double v = 0; for (int g = 0; g < 64; g++) v += fabs(A[g]); double w = 0; for (int g = 0; g < 64; g++) w += fabs(B[g]);
                if (v + w > best[s]) { best[s] = v + w; for (int64_t j = 0; j < m; j++) val[o[j]] = x[j]; }
            }
        }
        free(x); free(E);
    }
    return bad;
}

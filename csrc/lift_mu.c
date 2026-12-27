/* The multipliers of a solved round on the rows of the split table (search/strip_implicit_lp.py, lift_mu; 2026-12-26).
   Old rows: vertex by vertex (deg0 of them), letters c0 increasing, multipliers mu0.  New vertex v has the image im[v] in the old table (-1: none) under the symmetry el[v], which takes its
   letter c to maps[64 el[v] + c].  P(v, c) = mu0(image row) / outflow of the image; pi starts as the outflow shared among the preimages and takes `steps` steps of the chain P.
   out[row] = pi(v) P(v, c).  Returns the lifted mass, or -1 if letters are not increasing. */
#include <stdint.h>
#include <stdlib.h>
double lift_mu(int64_t n0, const uint8_t *deg0, const uint8_t *c0, const float *mu0, int64_t n1, const int64_t *im, const uint8_t *el, const uint8_t *maps,
               const uint8_t *deg, const uint8_t *c, const int32_t *dst, int steps, float *out) {
    int64_t *first = malloc((n0 + 1) * sizeof *first); uint64_t *lets = calloc(n0, sizeof *lets); double *o = calloc(n0, sizeof *o);
    int32_t *over = calloc(n0, sizeof *over); double *pi = malloc(n1 * sizeof *pi), *nw = malloc(n1 * sizeof *nw), total = 0;
    if (!first || !lets || !o || !over || !pi || !nw) return -2;
    int64_t r = 0;
    for (int64_t v = 0; v < n0; v++) {
        first[v] = r;
        for (int k = 0; k < deg0[v]; k++, r++) {
            if (k && c0[r] <= c0[r - 1]) return -1;
            lets[v] |= (uint64_t)1 << c0[r]; o[v] += mu0[r] > 0 ? mu0[r] : 0;
        }
    }
    for (int64_t v = 0; v < n1; v++) if (im[v] >= 0) over[im[v]]++;
    r = 0;
    for (int64_t v = 0; v < n1; v++) {
        const int64_t i = im[v]; const uint8_t *m = maps + 64 * el[v]; const double ov = i >= 0 ? o[i] : 0;
        pi[v] = i >= 0 ? ov / over[i] : 0;
        for (int k = 0; k < deg[v]; k++, r++) {
            const uint64_t bit = (uint64_t)1 << m[c[r]];
            const int64_t j = ov > 0 && (lets[i] & bit) ? first[i] + __builtin_popcountll(lets[i] & (bit - 1)) : -1;
            out[r] = j >= 0 && mu0[j] > 0 ? (float)(mu0[j] / ov) : 0;
        }
    }
    for (int s = 0; s < steps; s++) {
        for (int64_t v = 0; v < n1; v++) nw[v] = 0;
        r = 0;
        for (int64_t v = 0; v < n1; v++) { if (pi[v] == 0) { r += deg[v]; continue; } for (int k = 0; k < deg[v]; k++, r++) if (out[r] != 0) nw[dst[r]] += pi[v] * out[r]; }
        double *t = pi; pi = nw; nw = t;
    }
    r = 0;
    for (int64_t v = 0; v < n1; v++) { total += pi[v]; for (int k = 0; k < deg[v]; k++, r++) out[r] = (float)(pi[v] * out[r]); }
    free(first); free(lets); free(o); free(over); free(pi); free(nw);
    return total;
}

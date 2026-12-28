/* Real patterns against a tie (2026-12-28, ROADMAP A.5).

   With unlimited memory the marked programme bounds, for a function Theta of the windows (x, F(x)) on 3 x 3 cells, the mean over the cells of
       e = x + F(x) - 1 + Theta(x, F(x)) - Theta(F(x), F(F(x)))
   over ALL configurations x, not only over oscillators.  This program looks for tori with a large mean by annealing: single cells flip, E is the sum of e.
   A mean above the value of a certificate with this Theta is impossible (a test of both programs).

   usage: tie_anneal THETA ROWS COLS SWEEPS T0 T1 RUNS SEED OUT      THETA: 2^18 doubles by x | y << 9 (bit 3 row + column); 8 <= COLS <= 52, 8 <= ROWS <= 256
   OUT (appended): per run ROWS uint64 (the rows of the best x, bit 0 = column 0); stdout: run, best mean, density of x, F(x), F(F(x)) */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
typedef uint64_t u64;
static float TH[1 << 18]; static int R, C; static u64 FULL;
static inline u64 rng(u64 *s) { u64 z = (*s += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static inline u64 lf(u64 a) { return ((a << 1) | (a >> (C - 1))) & FULL; }
static inline u64 rt(u64 a) { return ((a >> 1) | (a << (C - 1))) & FULL; }
static inline u64 life(u64 a, u64 b, u64 c) {                       /* the middle row one generation later */
    const u64 v[8] = {lf(a), a, rt(a), lf(b), rt(b), lf(c), c, rt(c)}; u64 s0 = 0, s1 = 0, s2 = 0;
    for (int i = 0; i < 8; i++) { const u64 k0 = s0 & v[i], k1 = s1 & k0; s0 ^= v[i]; s1 ^= k0; s2 |= k1; }                /* s2: four or more */
    return s1 & ~s2 & (s0 | b);
}
static inline u64 ext(u64 a) { return a << 4 | a >> (C - 4) | (a & 15) << (C + 4); }                                        /* column c at bit c + 4 */
static inline int win(const u64 *e, int r0, int r1, int r2, int c) { return (int)((e[r0] >> (c + 3) & 7) | (e[r1] >> (c + 3) & 7) << 3 | (e[r2] >> (c + 3) & 7) << 6); }
#define M(r) (((r) + 2 * R) % R)
static double total(const u64 *x) {
    u64 y[256], z[256], ex[256], ey[256], ez[256]; double s = 0;
    for (int r = 0; r < R; r++) y[r] = life(x[M(r - 1)], x[r], x[M(r + 1)]);
    for (int r = 0; r < R; r++) z[r] = life(y[M(r - 1)], y[r], y[M(r + 1)]);
    for (int r = 0; r < R; r++) ex[r] = ext(x[r]), ey[r] = ext(y[r]), ez[r] = ext(z[r]);
    for (int r = 0; r < R; r++) { s += __builtin_popcountll(x[r]) + __builtin_popcountll(y[r]) - C;
        for (int c = 0; c < C; c++) { const int a = M(r - 1), b = M(r + 1), p = win(ex, a, r, b, c), q = win(ey, a, r, b, c), t = win(ez, a, r, b, c); s += TH[p | q << 9] - TH[q | t << 9]; } }
    return s;
}
static double run(u64 seed, long sweeps, double t0, double t1, u64 *best) {
    u64 x[256], y[256], z[256], ex[256], ey[256], ez[256], s = seed; static __thread float A[256][64], B[256][64];
    const int thr = 200 + (int)(rng(&s) % 400);                    /* a start with a density of 0.2 to 0.6 */
    for (int r = 0; r < R; r++) { x[r] = 0; for (int c = 0; c < C; c++) x[r] |= (u64)((int)(rng(&s) % 1000) < thr) << c; }
    for (int r = 0; r < R; r++) y[r] = life(x[M(r - 1)], x[r], x[M(r + 1)]);
    for (int r = 0; r < R; r++) z[r] = life(y[M(r - 1)], y[r], y[M(r + 1)]);
    for (int r = 0; r < R; r++) ex[r] = ext(x[r]), ey[r] = ext(y[r]), ez[r] = ext(z[r]);
    for (int r = 0; r < R; r++) for (int c = 0; c < C; c++) { const int a = M(r - 1), b = M(r + 1), q = win(ey, a, r, b, c); A[r][c] = TH[win(ex, a, r, b, c) | q << 9]; B[r][c] = TH[q | win(ez, a, r, b, c) << 9]; }
    double E = total(x), top = E; memcpy(best, x, 8 * R);
    for (long sw = 0; sw < sweeps; sw++) {
        const double T = t0 * pow(t1 / t0, (double)sw / sweeps);
        for (int k = 0; k < R * C; k++) {
            const u64 g = rng(&s); const int r = (int)((g & 0xFFFFFFFF) % R), c = (int)((g >> 32) % C);
            u64 X[9], Y[9], Z[9], eX[9], eY[9], eZ[9]; int id[9];   /* rows r - 4 .. r + 4 */
            for (int i = 0; i < 9; i++) { id[i] = M(r + i - 4); X[i] = x[id[i]]; Y[i] = y[id[i]]; Z[i] = z[id[i]]; eX[i] = ex[id[i]]; eY[i] = ey[id[i]]; eZ[i] = ez[id[i]]; }
            X[4] ^= 1ULL << c; eX[4] = ext(X[4]);
            double d = (X[4] >> c & 1) ? 1 : -1;
            for (int i = 3; i <= 5; i++) { const u64 n = life(X[i - 1], X[i], X[i + 1]); d += __builtin_popcountll(n) - __builtin_popcountll(Y[i]); if (n != Y[i]) { Y[i] = n; eY[i] = ext(n); } }
            for (int i = 2; i <= 6; i++) { const u64 n = life(Y[i - 1], Y[i], Y[i + 1]); if (n != Z[i]) { Z[i] = n; eZ[i] = ext(n); } }
            float na[5][5], nb[7][7]; double e = 0;
            for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) { int cc = c + j - 3; if (cc < 0) cc += C; if (cc >= C) cc -= C; const int q = win(eY, i, i + 1, i + 2, cc);
                nb[i][j] = TH[q | win(eZ, i, i + 1, i + 2, cc) << 9]; e -= nb[i][j] - B[id[i + 1]][cc];
                if (i >= 1 && i <= 5 && j >= 1 && j <= 5) { na[i - 1][j - 1] = TH[win(eX, i, i + 1, i + 2, cc) | q << 9]; e += na[i - 1][j - 1] - A[id[i + 1]][cc]; } }
            d += e;
            if (d < 0 && exp(d / T) < (double)(rng(&s) >> 11) * 0x1p-53) continue;
            E += d;
            x[r] = X[4]; ex[r] = eX[4];
            for (int i = 2; i <= 6; i++) { y[id[i]] = Y[i]; ey[id[i]] = eY[i]; z[id[i]] = Z[i]; ez[id[i]] = eZ[i]; }
            for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) { int cc = c + j - 3; if (cc < 0) cc += C; if (cc >= C) cc -= C; B[id[i + 1]][cc] = nb[i][j]; if (i >= 1 && i <= 5 && j >= 1 && j <= 5) A[id[i + 1]][cc] = na[i - 1][j - 1]; }
            if (E > top + 1e-9) { top = E; memcpy(best, x, 8 * R); }
        }
    }
    return total(best);
}
int main(int argc, char **argv) {
    if (argc < 10) { fprintf(stderr, "usage: tie_anneal THETA ROWS COLS SWEEPS T0 T1 RUNS SEED OUT\n"); return 2; }
    FILE *f = fopen(argv[1], "rb"); double *t = malloc(8 << 18); if (!f || fread(t, 8, 1 << 18, f) != 1 << 18) return 2; fclose(f); for (int i = 0; i < 1 << 18; i++) TH[i] = (float)t[i];
    R = atoi(argv[2]); C = atoi(argv[3]); if (C < 8 || C > 52 || R < 9 || R > 256) return 2; FULL = (1ULL << C) - 1;
    const int runs = atoi(argv[7]); const u64 seed = strtoull(argv[8], 0, 10); u64 *best = calloc(runs * (size_t)R, 8); double *v = malloc(8 * runs);
#pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < runs; i++) v[i] = run(seed * 1000003 + i, atol(argv[4]), atof(argv[5]), atof(argv[6]), best + (size_t)i * R);
    f = fopen(argv[9], "ab"); if (!f || fwrite(best, 8, runs * (size_t)R, f) != runs * (size_t)R || fclose(f)) return 2;
    for (int i = 0; i < runs; i++) { u64 a[256], b[256]; const u64 *x = best + (size_t)i * R; int n0 = 0, n1 = 0, n2 = 0;
        for (int r = 0; r < R; r++) a[r] = life(x[M(r - 1)], x[r], x[M(r + 1)]);
        for (int r = 0; r < R; r++) b[r] = life(a[M(r - 1)], a[r], a[M(r + 1)]);
        for (int r = 0; r < R; r++) n0 += __builtin_popcountll(x[r]), n1 += __builtin_popcountll(a[r]), n2 += __builtin_popcountll(b[r]);
        printf("%d %.7f %.4f %.4f %.4f\n", i, v[i] / (R * C), (double)n0 / (R * C), (double)n1 / (R * C), (double)n2 / (R * C)); }
    return 0;
}

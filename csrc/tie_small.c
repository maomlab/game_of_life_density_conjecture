/* Every configuration x on an R x C torus against a tie theta(centre, live neighbours) of ONE generation (2026-12-29, ROADMAP G.8): the largest sum over the torus of
       e = x + F(x) - 1 + theta(x) - theta(F(x)),
   by complete enumeration.  All are sums of counts: H(z)[c][n] = how many cells of z have centre c and n live neighbours, so E = |x| + |F(x)| - RC + <theta, H(x) - H(F(x))>.
   usage: tie_small THETA18 R C KEEP OUT [SHIFT: the torus closes with this shift between the last row and the first]     THETA18: 18 doubles, theta[c][n] at 9 c + n; R C <= 30, R, C >= 3; OUT: the KEEP best different (c, H(x) - H(F(x))) with E > 1e-9, text; stdout: the largest E and x
   build: gcc -O3 -march=native -fopenmp -o bin/tie_small csrc/tie_small.c -lm */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint32_t u32;
static int R, C, N, SH; static u32 all, col0, colL;
static inline u32 right(u32 x) { return ((x & ~colL) << 1) | ((x & colL) >> (C - 1)); }
static inline u32 left(u32 x) { return ((x & ~col0) >> 1) | ((x & col0) << (C - 1)); }
static inline u32 rot(u32 r, int k) { return k ? ((r << k) | (r >> (C - k))) & ((1u << C) - 1) : r; }                       /* a row, turned by k */
static inline u32 up(u32 x) { return ((x << C) & all) | rot(x >> (N - C), SH); }                           /* the last row comes back as the first, moved by SH */
static inline u32 down(u32 x) { return (x >> C) | rot(x & ((1u << C) - 1), (C - SH) % C) << (N - C); }
static inline void count(u32 x, u32 *s) {                    /* the number of live neighbours of every cell in four bit planes */
    const u32 l = left(x), r = right(x), a = l ^ r, b = l & r, t0 = a ^ x, t1 = b | (a & x);              /* t: three in a row */
    const u32 u0 = up(t0), u1 = up(t1), d0 = down(t0), d1 = down(t1);
    const u32 p0 = u0 ^ d0, c0 = u0 & d0, q = u1 ^ d1, p1 = q ^ c0, p2 = (u1 & d1) | (q & c0);            /* up + down */
    const u32 k0 = p0 & a; s[0] = p0 ^ a;
    const u32 v = p1 ^ b, k1 = (p1 & b) | (v & k0); s[1] = v ^ k0; s[2] = p2 ^ k1; s[3] = p2 & k1;
}
static inline void hist(u32 x, const u32 *s, int sign, int *h) {
    for (int n = 0; n < 9; n++) {
        const u32 m = (n & 1 ? s[0] : ~s[0]) & (n & 2 ? s[1] : ~s[1]) & (n & 4 ? s[2] : ~s[2]) & (n & 8 ? s[3] : ~s[3]) & all;
        h[9 + n] += sign * __builtin_popcount(m & x); h[n] += sign * __builtin_popcount(m & ~x);
    }
}
typedef struct { double E; u32 x; int c, h[18]; } Best;
static int diff(const Best *a, const Best *b) { return a->c != b->c || memcmp(a->h, b->h, sizeof a->h); }
static void put(Best *B, int *n, int keep, const Best *b) {
    for (int i = 0; i < *n; i++) if (!diff(B + i, b)) return;
    if (*n == keep) { if (b->E <= B[keep - 1].E) return; (*n)--; }
    int i = (*n)++; while (i && B[i - 1].E < b->E) { B[i] = B[i - 1]; i--; } B[i] = *b;
}
int main(int argc, char **argv) {
    double th[18]; FILE *f = fopen(argv[1], "rb"); if (!f || fread(th, 8, 18, f) != 18) return 1; fclose(f);
    R = atoi(argv[2]); C = atoi(argv[3]); N = R * C; const int keep = atoi(argv[4]); SH = argc > 6 ? atoi(argv[6]) : 0; if (N > 30 || R < 3 || C < 3 || SH < 0 || SH >= C) return 2;
    all = (u32)((1ull << N) - 1); for (int r = 0; r < R; r++) { col0 |= 1u << (r * C); colL |= 1u << (r * C + C - 1); }
    Best *G = calloc(keep, sizeof *G); int ng = 0; double top = -1e300; u32 at = 0;
#pragma omp parallel
    {
        Best *B = calloc(keep, sizeof *B); int nb = 0; double t = -1e300; u32 w = 0;
#pragma omp for schedule(dynamic, 1 << 14)
        for (int64_t i = 0; i < (int64_t)1 << (N - 1); i++) {                          /* x and its translate by one row share E: the last cell may be taken dead unless all are alive in turn */
            const u32 x = (u32)i; u32 s[4], q[4]; int h[18] = {0};
            count(x, s); const u32 y = (s[1] & ~s[2] & ~s[3]) & (s[0] | x); count(y, q); hist(x, s, 1, h); hist(y, q, -1, h);
            const int c = __builtin_popcount(x) + __builtin_popcount(y) - N; double E = c; for (int k = 0; k < 18; k++) E += th[k] * h[k];
            if (E > t) { t = E; w = x; }
            if (E > 1e-9 && (nb < keep || E > B[nb - 1].E)) { Best b = {E, x, c, {0}}; memcpy(b.h, h, sizeof h); put(B, &nb, keep, &b); }
        }
#pragma omp critical
        { if (t > top) { top = t; at = w; } for (int i = 0; i < nb; i++) put(G, &ng, keep, B + i); }
    }
    printf("%d x %d shift %d: largest E %.9f (mean %.9f) at x = %u; %d different rows above 0 kept\n", R, C, SH, top, top / N, at, ng);
    f = fopen(argv[5], "w"); for (int i = 0; i < ng; i++) { fprintf(f, "%u %d", G[i].x, G[i].c); for (int k = 0; k < 18; k++) fprintf(f, " %d", G[i].h[k]); fprintf(f, "\n"); } fclose(f); return 0;
}

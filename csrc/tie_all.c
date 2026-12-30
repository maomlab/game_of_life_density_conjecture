/* Every configuration x on an R x C torus (closing with a shift) against any tie Theta on 3 x 3 windows (x, F(x)) (2026-12-29, ROADMAP H.6): the largest sums over the torus of
       e = x + F(x) - 1 + Theta(x, F(x)) - Theta(F(x), F(F(x))),   by complete enumeration.
   usage: tie_all THETA R C SHIFT KEEP OUT     THETA: 2^18 doubles by x | y << 9, block codes with cell (row r, column c) at bit 3 r + c (search/tie_real.py: codes); R C <= 30, R, C >= 3
   Row r of x: bits r C .. r C + C - 1; the row after the last is the first one moved by SHIFT: cell (R, c) = cell (0, (c + SHIFT) % C).
   OUT: the KEEP best configurations with different sums, one number a line; stdout: the largest sum.   build: gcc -O3 -march=native -fopenmp -o bin/tie_all csrc/tie_all.c */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef uint32_t u32;
static float T[1 << 18];
typedef struct { float E; u32 x; } Best;
static void put(Best *B, int *n, int keep, Best b) {
    for (int i = 0; i < *n; i++) { const float d = B[i].E - b.E; if (d < 1e-5f && d > -1e-5f) return; }
    if (*n == keep) { if (b.E <= B[keep - 1].E) return; (*n)--; }
    int i = (*n)++; while (i && B[i - 1].E < b.E) { B[i] = B[i - 1]; i--; } B[i] = b;
}
int main(int argc, char **argv) {
    if (argc < 7) return 1;
    double *t = malloc(8 << 18); FILE *f = fopen(argv[1], "rb"); if (!f || fread(t, 8, 1 << 18, f) != 1 << 18) return 1; fclose(f);
    for (int i = 0; i < 1 << 18; i++) T[i] = (float)t[i];
    const int R = atoi(argv[2]), C = atoi(argv[3]), S = atoi(argv[4]), N = R * C, keep = atoi(argv[5]);
    if (N > 30 || R < 3 || C < 3 || S < 0 || S >= C) return 2;
    int nb[30][9];                                                      /* the nine cells of the window around a cell, in the order of the codes */
    for (int r = 0; r < R; r++) for (int c = 0; c < C; c++) for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
        int a = r + i - 1, b = c + j - 1 + C;
        if (a < 0) { a += R; b += C - S; } else if (a >= R) { a -= R; b += S; }
        nb[r * C + c][3 * i + j] = a * C + b % C;
    }
    /* block codes of all cells by table: the low and the high half of x each give their part of every code */
    const int lo = N / 2, hi = N - lo; uint16_t (*L)[32] = calloc((size_t)1 << lo, sizeof *L), (*H)[32] = calloc((size_t)1 << hi, sizeof *H);
    for (int k = 0; k < N; k++) for (int q = 0; q < 9; q++) {
        const int b = nb[k][q];
        if (b < lo) { for (u32 v = 0; v < 1u << lo; v++) L[v][k] |= (v >> b & 1) << q; } else for (u32 v = 0; v < 1u << hi; v++) H[v][k] |= (v >> (b - lo) & 1) << q;
    }
    uint8_t life[512]; for (int v = 0; v < 512; v++) { const int n = __builtin_popcount(v & ~16); life[v] = n == 3 || (n == 2 && v >> 4 & 1); }
    Best *G = calloc(keep, sizeof *G); int ng = 0;
#pragma omp parallel
    {
        Best *B = calloc(keep, sizeof *B); int nb_ = 0;
#pragma omp for schedule(dynamic, 1 << 14)
        for (int64_t i = 0; i < (int64_t)1 << (N - 1); i++) {             /* any x but the full one has a translate whose last cell is dead */
            u32 g[3] = {(u32)i, 0, 0}; uint16_t w[3][32];
            for (int s = 0; s < 3; s++) {
                const uint16_t *l = L[g[s] & ((1u << lo) - 1)], *h = H[g[s] >> lo];
                for (int k = 0; k < 32; k++) w[s][k] = l[k] | h[k];
                if (s < 2) { u32 y = 0; for (int k = 0; k < N; k++) y |= (u32)life[w[s][k]] << k; g[s + 1] = y; }
            }
            float E = (float)(__builtin_popcount(g[0]) + __builtin_popcount(g[1]) - N);
            for (int k = 0; k < N; k++) E += T[w[0][k] | w[1][k] << 9] - T[w[1][k] | w[2][k] << 9];
            if (E > 1e-4f && (nb_ < keep || E > B[nb_ - 1].E)) put(B, &nb_, keep, (Best){E, g[0]});
        }
#pragma omp critical
        for (int i = 0; i < nb_; i++) put(G, &ng, keep, B[i]);
    }
    printf("%.7f %d\n", ng ? G[0].E : 0.f, ng);
    f = fopen(argv[6], "w"); for (int i = 0; i < ng; i++) fprintf(f, "%u\n", G[i].x); fclose(f); return 0;
}

/* The exact automaton "this row pair has one (two) admissible rows above it", over all given windows (2026-12-24).

   A row-pair word u_1 u_2 ... is read letter by letter (letters 0..15 as in strips.top).  State: the last two letters and the
   set of possible last two cells of the row above (rows=1: 4 x 4 bits; rows=2: with the row above that one, 16 x 16 bits).  A
   word is rejected as soon as the set is empty: then no row above exists whose interior windows all lie in the given set (and,
   for rows=2, no second row above it).  This is the limit of the width-w pruning automata D_w^up of search/strip_forbid.py.

   input: WL (262144 bytes, WL[l<<12 | m<<6 | r]), rows (1|2), OUT, MAXSTATES
   output OUT: int32 n, int32 n*16 transitions (-1 = reject; state 0 = start, 1..16 = one letter read).  Not minimized. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
static uint8_t WL[1 << 18];
static int col_up(int x, int u) { int d = 0; for (int t = 0; t < 2; t++) d |= ((x >> t) & 1) << (3 * t) | ((u >> (2 * t)) & 1) << (1 + 3 * t) | ((u >> (2 * t + 1)) & 1) << (2 + 3 * t); return d; }
static int newpair(int x, int u) { int p = 0; for (int t = 0; t < 2; t++) p |= ((x >> t) & 1) << (2 * t) | ((u >> (2 * t)) & 1) << (2 * t + 1); return p; }
/* a set is 16 masks: S[j] (j = cells of the last column, x + 4 y) has bit i set when (i, j) is possible (i: the column before) */
typedef struct { uint16_t s[16]; uint8_t u1, u0; } St;
static uint16_t M[16][16][16][16][16];     /* M[u2][u1][u0][j][k]: mask of i with (i, j, k) admissible */
static St *V; static int64_t n; static int32_t *H; static uint64_t CAP;
static uint64_t hs(const St *a) { uint64_t h = 1469598103934665603ULL; const uint64_t *p = (const uint64_t *)a->s; for (int i = 0; i < 4; i++) { h ^= p[i]; h *= 0x9E3779B97F4A7C15ULL; h ^= h >> 29; } h ^= (uint64_t)a->u1 << 4 | a->u0; h *= 0x9E3779B97F4A7C15ULL; return h ^ (h >> 31); }
int main(int argc, char **argv) {
    if (argc < 5) return 2;
    FILE *f = fopen(argv[1], "rb"); if (!f || fread(WL, 1, sizeof WL, f) != sizeof WL) return 2; fclose(f);
    int rows = atoi(argv[2]); int64_t maxn = atoll(argv[4]);
    int J = rows == 1 ? 4 : 16;
    for (int u2 = 0; u2 < 16; u2++) for (int u1 = 0; u1 < 16; u1++) for (int u0 = 0; u0 < 16; u0++)
        for (int j = 0; j < J; j++) for (int k = 0; k < J; k++) for (int i = 0; i < J; i++) {
            int ok = WL[(col_up(i & 3, u2) << 12) | (col_up(j & 3, u1) << 6) | col_up(k & 3, u0)];
            if (ok && rows == 2) ok = WL[(col_up(i >> 2, newpair(i & 3, u2)) << 12) | (col_up(j >> 2, newpair(j & 3, u1)) << 6) | col_up(k >> 2, newpair(k & 3, u0))];
            if (ok) M[u2][u1][u0][j][k] |= 1 << i;
        }
    V = malloc(sizeof(St) * maxn); int32_t *T = malloc(64 * maxn);
    CAP = 1; while (CAP < 2 * (uint64_t)maxn) CAP <<= 1;
    H = malloc(4 * CAP); memset(H, 0xff, 4 * CAP);
    /* 0 start, 1..16 one letter, then the two-letter states with every pair of cells */
    n = 17; memset(V, 0, 17 * sizeof(St));
    for (int g = 0; g < 16; g++) T[g] = 1 + g;
    #define ADD(q, id) do { uint64_t h_ = hs(&(q)) & (CAP - 1); while (H[h_] >= 0 && memcmp(&V[H[h_]], &(q), sizeof(St))) h_ = (h_ + 1) & (CAP - 1); \
        if (H[h_] < 0) { if (n >= maxn) { fprintf(stderr, "more than %lld states\n", (long long)maxn); return 3; } V[n] = (q); H[h_] = (int32_t)n++; } id = H[h_]; } while (0)
    for (int a = 0; a < 16; a++) for (int b = 0; b < 16; b++) { St q; memset(&q, 0, sizeof q); for (int j = 0; j < J; j++) q.s[j] = (uint16_t)((1u << J) - 1); q.u1 = a; q.u0 = b; int32_t id; ADD(q, id); T[(1 + a) * 16 + b] = id; }
    int64_t lo = 17; int level = 0; St *B = NULL;
    while (lo < n) {
        int64_t hi = n, m = hi - lo; if (m > (1 << 20)) { hi = lo + (1 << 20); m = 1 << 20; }
        B = realloc(B, sizeof(St) * 16 * m);
#pragma omp parallel for schedule(dynamic, 256)
        for (int64_t i = 0; i < m; i++) for (int g = 0; g < 16; g++) {
            St *q = &B[i * 16 + g]; const St *p = &V[lo + i]; memset(q, 0, sizeof *q); q->u1 = p->u0; q->u0 = g;
            for (int k = 0; k < J; k++) { uint16_t z = 0; for (int j = 0; j < J; j++) if (p->s[j] & M[p->u1][p->u0][g][j][k]) z |= 1 << j; q->s[k] = z; }
        }
        for (int64_t i = 0; i < m; i++) for (int g = 0; g < 16; g++) {
            St *q = &B[i * 16 + g]; int any = 0; for (int k = 0; k < J; k++) any |= q->s[k];
            int32_t id = -1; if (any) ADD(*q, id);
            T[(lo + i) * 16 + g] = id;
        }
        lo = hi; level++;
    }
    f = fopen(argv[3], "wb"); int32_t nn = (int32_t)n; fwrite(&nn, 4, 1, f); if (fwrite(T, 4, 16 * n, f) != (size_t)(16 * n)) return 2; fclose(f);
    printf("states %lld\n", (long long)n);
    return 0;
}

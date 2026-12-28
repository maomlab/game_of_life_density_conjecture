/* The slack of every row of a marked strip programme at a point (2026-12-27, ROADMAP P.2): how many rows, and how many vertices, a working set needs.
   slack = h(v) - h(t) - w, w as in csrc/marked_bf.c, here in doubles; the graph is that of csrc/marked_orbits.c.

   input: PRE.meta .key .deg .c .dst .blk .tab; NAME.wphi (float64 64 K), NAME.wg (float32 2^27: chi - eta + f + Theta - Theta by the block code prefix << 3 | marks of b), NAME.wh (float64 nv)
   usage: marked_slack PRE NAME            prints for bounds from 1e-6 to 8 the rows below, those of them with a mark in the block, silent ones, and the vertices that touch such a row */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <omp.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static int top_(int d) { int r = 0; for (int rr = -1; rr <= 0; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << ((rr + 1) + 2 * t); return r; }
static int bot_(int d) { int r = 0; for (int rr = 0; rr <= 1; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << (rr + 2 * t); return r; }
static int flipp(int g) { return ((g & 5) << 1) | ((g >> 1) & 5); }
static void *rd(const char *pre, const char *ext, size_t want) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s.%s", pre, ext); FILE *f = fopen(nm, "rb"); if (!f) { fprintf(stderr, "cannot read %s\n", nm); exit(2); }
    fseek(f, 0, SEEK_END); const size_t n = ftell(f); rewind(f); if (want && n != want) { fprintf(stderr, "%s has %zu bytes, not %zu\n", nm, n, want); exit(2); }
    char *p = malloc(n + 8); if (!p || fread(p, 1, n, f) != n) { fprintf(stderr, "short %s\n", nm); exit(2); } fclose(f); return p;
}
#define NB 24
static const double CUT[NB] = {-1e-2, -1e-3, -1e-4, 1e-6, 1e-5, 1e-4, 3e-4, 1e-3, 3e-3, 0.01, 0.02, 0.03, 0.05, 0.07, 0.1, 0.15, 0.2, 0.3, 0.5, 0.7, 1, 2, 4, 8};
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: marked_slack PRE NAME\n"); return 2; }
    const double t0 = now(); const int64_t *meta = rd(argv[1], "meta", 16); const int64_t nv = meta[0], ne = meta[1];
    uint64_t *key = rd(argv[1], "key", 8 * nv); uint16_t *deg = rd(argv[1], "deg", 2 * nv); uint8_t *cc = rd(argv[1], "c", ne); uint32_t *dst = rd(argv[1], "dst", 4 * ne), *blk = rd(argv[1], "blk", 4 * nv);
    const int64_t K = *(int32_t *)rd(argv[1], "tab", 0); const double *P = rd(argv[2], "wphi", 512 * K), *h = rd(argv[2], "wh", 8 * nv); const float *G = rd(argv[2], "wg", (size_t)4 << 27);
    int T[64], B[64]; static uint8_t OWN[1 << 18]; for (int d = 0; d < 64; d++) { T[d] = top_(d); B[d] = flipp(bot_(d)); }
    for (int w = 0; w < (1 << 18); w++) {
        const int d[3] = {w >> 12, (w >> 6) & 63, w & 63}; int n = 0; for (int c = 0; c < 3; c++) for (int r = 0; r < 3; r++) n += (d[c] >> (3 + r)) & 1;
        const int y = (d[1] >> 4) & 1; n -= y; OWN[w] = (uint8_t)((n == 3 || (y && n == 2)) ^ ((d[1] >> 1) & 1));
    }
    int64_t *off = malloc(8 * (nv + 1)); off[0] = 0; for (int64_t i = 0; i < nv; i++) off[i + 1] = off[i] + deg[i]; if (off[nv] != ne) return 2;
    uint8_t *lo = malloc(nv); memset(lo, NB, nv);                      /* the lowest class of a row at the vertex */
    int64_t all[NB + 1] = {0}, mk[NB + 1] = {0}, sl[NB + 1] = {0}, vx[NB + 1] = {0};
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:all, mk, sl)
    for (int64_t i = 0; i < nv; i++) {
        const uint64_t q = key[i]; const int64_t k = ((q >> 25) & 0x1FFFFFF) * 64, kk = (q & 0x1FFFFFF) * 64; const uint32_t pr = blk[i];
        for (int64_t e = off[i]; e < off[i + 1]; e++) {
            const int by = cc[e], c = by & 63; double w; int silent = 1, mark = 0;
            if ((pr >> 30 & 1) && (by & 64)) w = P[k + c]; else if ((pr >> 31) && (by & 128)) w = P[kk + c];
            else { const int mp = by >> 6 & 1, mq = by >> 7, own = OWN[((q >> 50) << 6) | c]; const uint32_t code = (pr & 0x3FFFFFFF) << 3 | mp | own << 1 | mq << 2;
                   w = G[code] + P[k + (T[c] | mp << 4 | own << 5)] + P[kk + (B[c] | mq << 4 | own << 5)]; silent = 0; mark = (code & 511) != 0; }
            const double s = h[i] - h[dst[e]] - w; int b = 0; while (b < NB && s >= CUT[b]) b++;
            all[b]++; mk[b] += mark; sl[b] += silent;
            if (b < lo[i]) __atomic_store_n(&lo[i], b, __ATOMIC_RELAXED);
            uint8_t x = __atomic_load_n(&lo[dst[e]], __ATOMIC_RELAXED); while (b < x && !__atomic_compare_exchange_n(&lo[dst[e]], &x, b, 1, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {}
        }
    }
    for (int64_t i = 0; i < nv; i++) vx[lo[i]]++;
    printf("%lld vertices, %lld rows (%.0fs)\n%10s %14s %8s %14s %12s %14s %8s\n", (long long)nv, (long long)ne, now() - t0, "slack <", "rows", "share", "with a mark", "silent", "vertices", "share");
    int64_t a = 0, m = 0, s = 0, v = 0;
    for (int b = 0; b <= NB; b++) { a += all[b]; m += mk[b]; s += sl[b]; v += vx[b]; printf("%10.3g %14lld %8.4f %14lld %12lld %14lld %8.4f\n", b < NB ? CUT[b] : INFINITY, (long long)a, (double)a / ne, (long long)m, (long long)s, (long long)v, (double)v / nv); }
    return 0;
}

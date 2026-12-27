/* Two-step masses of the dual on marked strips (csrc/marked_orbits.c), for search/marked_split.py (2026-12-27): csrc/orbit_defect.c for 64 letters, on the contexts that carry mass only.

   For every context (state s, letter g) of a row pair with positive mass and every next letter g': M[n][g'] = the mass of "a row pair in state s reads g and then g'", over top pairs and
   bottom pairs (read upside down).  usage: marked_defect PRE MU OUT       MU: float32 per row; OUT.ctx (int64, s * 64 + g, increasing), OUT.m (float64, n x 64)
   With LAB (uint8 per context, K * 64) in place of MU:  marked_defect PRE LAB OUT count     OUT (int64 K): rows added by splitting each state alone. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
static int top_(int d) { int r = 0; for (int rr = -1; rr <= 0; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << ((rr + 1) + 2 * t); return r; }
static int bot_(int d) { int r = 0; for (int rr = 0; rr <= 1; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << (rr + 2 * t); return r; }
static int flipp(int g) { return ((g & 5) << 1) | ((g >> 1) & 5); }
static int flip3(int x) { return ((x & 1) << 2) | (x & 2) | ((x >> 2) & 1); }
static int flipc(int d) { return flip3(d & 7) | (flip3(d >> 3) << 3); }
static void *rd(const char *pre, const char *ext, size_t *n) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s%s%s", pre, *ext ? "." : "", ext);
    FILE *f = fopen(nm, "rb"); if (!f) { fprintf(stderr, "cannot read %s\n", nm); exit(2); }
    fseek(f, 0, SEEK_END); size_t len = ftell(f); fseek(f, 0, SEEK_SET);
    void *p = malloc(len + 8); if (!p || fread(p, 1, len, f) != len) { fprintf(stderr, "short %s\n", nm); exit(2); } fclose(f);
    if (n) *n = len; return p;
}
static void wr(const char *pre, const char *ext, const void *p, size_t sz, size_t n) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s%s%s", pre, *ext ? "." : "", ext);
    FILE *f = fopen(nm, "wb"); if (!f || fwrite(p, sz, n, f) != n || fclose(f)) { fprintf(stderr, "cannot write %s\n", nm); exit(2); }
}
static inline uint64_t mk(int a, int b, uint64_t k, uint64_t q) { return ((uint64_t)a << 56) | ((uint64_t)b << 50) | (k << 25) | q; }
static uint8_t OWN[1 << 18];
int main(int argc, char **argv) {
    if (argc < 4) return 2;
    size_t len; int64_t *meta = rd(argv[1], "meta", NULL), nv = meta[0], ne = meta[1];
    uint64_t *key = rd(argv[1], "key", NULL); uint16_t *deg = rd(argv[1], "deg", NULL); uint8_t *cc = rd(argv[1], "c", NULL);
    uint32_t *dst = rd(argv[1], "dst", NULL); int32_t *tab0 = rd(argv[1], "tab", &len); const int64_t K = tab0[0]; const int32_t *TAB = tab0 + 1;
    if (len != 4 + 256 * (size_t)K) { fprintf(stderr, "64-letter tables only\n"); return 2; }
    int T[64], B[64], CF[64]; for (int d = 0; d < 64; d++) { T[d] = top_(d); B[d] = flipp(bot_(d)); CF[d] = flipc(d); }
    for (int w = 0; w < (1 << 18); w++) {                           /* letters of a, b, c: bits 0-2 x, 3-5 y */
        int l = w >> 12, m = (w >> 6) & 63, r = w & 63, n = __builtin_popcount(l >> 3) + __builtin_popcount(r >> 3) + __builtin_popcount((m >> 3) & 5), y = (m >> 4) & 1;
        OWN[w] = (uint8_t)((n == 3 || (y && n == 2)) ^ ((m >> 1) & 1));
    }
    int64_t *off = malloc(8 * (nv + 1)); off[0] = 0; for (int64_t i = 0; i < nv; i++) off[i + 1] = off[i] + deg[i];
    /* the two contexts of row e of vertex i, and how its target lies in the list: 1 as it is, 2 upside down, 3 both */
#define ROW(i, e) const uint64_t q_ = key[i]; const int a_ = (int)(q_ >> 56), b_ = (int)((q_ >> 50) & 63), c_ = cc[e] & 63, ow_ = OWN[(a_ << 12) | (b_ << 6) | c_]; \
        const int64_t x = (int64_t)((q_ >> 25) & 0x1FFFFFF) * 64 + (T[c_] | ((cc[e] >> 6) & 1) << 4 | ow_ << 5), y = (int64_t)(q_ & 0x1FFFFFF) * 64 + (B[c_] | (cc[e] >> 7) << 4 | ow_ << 5); \
        const uint64_t z_ = key[dst[e]]; const int how = (mk(b_, c_, TAB[x], TAB[y]) == z_) | (mk(CF[b_], CF[c_], TAB[y], TAB[x]) == z_) << 1
    int64_t bad = 0;
    if (argc > 4) {
        uint8_t *lab = rd(argv[2], "", &len), *m = calloc(nv, 1); int64_t *cost = calloc(K, 8);
        if (len != 64 * (size_t)K) { fprintf(stderr, "bad LAB\n"); return 2; }
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:bad)
        for (int64_t i = 0; i < nv; i++) for (int64_t e = off[i]; e < off[i + 1]; e++) {
            ROW(i, e); if (!how) { bad++; continue; }
            const uint8_t lp = (uint8_t)(1 << lab[x]), lq = (uint8_t)(1 << lab[y]), v = (uint8_t)((how & 1 ? lp | lq << 3 : 0) | (how & 2 ? lq | lp << 3 : 0));
            if ((__atomic_load_n(&m[dst[e]], __ATOMIC_RELAXED) & v) != v) __atomic_fetch_or(&m[dst[e]], v, __ATOMIC_RELAXED);
        }
        if (bad) { fprintf(stderr, "%lld rows do not match their targets\n", (long long)bad); return 2; }
        for (int64_t i = 0; i < nv; i++) {
            const int x = __builtin_popcount(m[i] & 7), y = __builtin_popcount(m[i] >> 3);
            if (x > 1) cost[(key[i] >> 25) & 0x1FFFFFF] += (int64_t)(x - 1) * deg[i];
            if (y > 1) cost[key[i] & 0x1FFFFFF] += (int64_t)(y - 1) * deg[i];
        }
        wr(argv[3], "", cost, 8, K); return 0;
    }
    float *mu = rd(argv[2], "", &len); if (len != 4 * (size_t)ne) { fprintf(stderr, "bad MU\n"); return 2; }
    /* vertices and contexts with mass */
    int32_t *vi = malloc(4 * nv); int64_t na = 0; uint8_t *has = calloc(64 * (size_t)K, 1);
    for (int64_t i = 0; i < nv; i++) { int p = 0; for (int64_t e = off[i]; e < off[i + 1]; e++) p |= mu[e] > 0; vi[i] = p ? (int32_t)na++ : -1; }
    float *L = calloc((size_t)na * 128 + 1, 4);
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:bad)
    for (int64_t i = 0; i < nv; i++) if (vi[i] >= 0) {
        double l[128] = {0}, s = 0;
        for (int64_t e = off[i]; e < off[i + 1]; e++) if (mu[e] > 0) {
            ROW(i, e); if (!how) { bad++; continue; }
            l[x & 63] += mu[e]; l[64 + (y & 63)] += mu[e]; s += mu[e];
            __atomic_store_n(&has[x], 1, __ATOMIC_RELAXED); __atomic_store_n(&has[y], 1, __ATOMIC_RELAXED);
        }
        for (int j = 0; j < 128; j++) L[(size_t)vi[i] * 128 + j] = (float)(l[j] / s);
    }
    if (bad) { fprintf(stderr, "%lld rows do not match their targets\n", (long long)bad); return 2; }
    int64_t n = 0; for (int64_t j = 0; j < 64 * K; j++) n += has[j];
    int64_t *ctx = malloc(8 * n + 8); int32_t *at = malloc(4 * 64 * (size_t)K); n = 0;
    for (int64_t j = 0; j < 64 * K; j++) if (has[j]) { ctx[n] = j; at[j] = (int32_t)n++; }
    double *M = calloc((size_t)n * 64 + 1, 8), lost = 0;
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:lost)
    for (int64_t i = 0; i < nv; i++) if (vi[i] >= 0) for (int64_t e = off[i]; e < off[i + 1]; e++) if (mu[e] > 0) {
        if (vi[dst[e]] < 0) { lost += mu[e]; continue; }                 /* the dual is stationary only up to the solver's tolerance */
        ROW(i, e); const float *l = L + (size_t)vi[dst[e]] * 128; const double w = how == 3 ? 0.5 * mu[e] : mu[e];
        double *mx = M + (size_t)at[x] * 64, *my = M + (size_t)at[y] * 64;
        for (int h = 0; h < 64; h++) {
            const double u = (how & 1 ? w * l[h] : 0) + (how & 2 ? w * l[64 + h] : 0), v = (how & 1 ? w * l[64 + h] : 0) + (how & 2 ? w * l[h] : 0);
            if (u > 0) {
#pragma omp atomic
                mx[h] += u; }
            if (v > 0) {
#pragma omp atomic
                my[h] += v; }
        }
    }
    fprintf(stderr, "%lld contexts with mass, %lld of %lld vertices; %.1e of the mass leads to vertices without\n", (long long)n, (long long)na, (long long)nv, lost);
    wr(argv[3], "ctx", ctx, 8, n); wr(argv[3], "m", M, 8, 64 * n);
    return 0;
}

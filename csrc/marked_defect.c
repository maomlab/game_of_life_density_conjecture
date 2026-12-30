/* Two-step masses of the dual on marked strips (csrc/marked_orbits.c), for search/marked_split.py (2026-12-27): csrc/orbit_defect.c for 64 letters, on the contexts that carry mass only.

   For every context (state s, letter g) of a row pair with positive mass and every next letter g': M[n][g'] = the mass of "a row pair in state s reads g and then g'", over top pairs and
   bottom pairs (read upside down).  usage: marked_defect PRE MU OUT       MU: float32 per row; OUT.ctx (int64, s * 64 + g, increasing), OUT.m (float64, n x 64)
   Silent steps (2026-12-28; bits 30 and 31 of .blk, csrc/marked_orbits.c): the pair that steps has the context (state, number of the step), the other one waits; what it does next is looked up
   behind the wait.
   With LAB (uint8 per context, K * 64) in place of MU:  marked_defect PRE LAB OUT count     OUT (int64 K): rows added by splitting each state alone. */
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <omp.h>
static int top_(int d) { int r = 0; for (int rr = -1; rr <= 0; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << ((rr + 1) + 2 * t); return r; }
static int bot_(int d) { int r = 0; for (int rr = 0; rr <= 1; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << (rr + 2 * t); return r; }
static int flipp(int g) { return ((g & 5) << 1) | ((g >> 1) & 5); }
static int flip3(int x) { return ((x & 1) << 2) | (x & 2) | ((x >> 2) & 1); }
static int flipc(int d) { return flip3(d & 7) | (flip3(d >> 3) << 3); }
static void *rd(const char *pre, const char *ext, size_t *n) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s%s%s", pre, *ext ? "." : "", ext);
    const int fd = open(nm, O_RDONLY); struct stat st; if (fd < 0 || fstat(fd, &st)) { fprintf(stderr, "cannot read %s\n", nm); exit(2); }      /* mapped: 9 bytes a row need not be in memory at once */
    const size_t len = (size_t)st.st_size; void *p = len ? mmap(NULL, len, PROT_READ, MAP_PRIVATE, fd, 0) : malloc(8); if (p == MAP_FAILED) { fprintf(stderr, "cannot map %s\n", nm); exit(2); } close(fd);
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
    uint32_t *dst = rd(argv[1], "dst", NULL), *blk = rd(argv[1], "blk", NULL); int32_t *tab0 = rd(argv[1], "tab", &len); const int64_t K = tab0[0]; const int32_t *TAB = tab0 + 1;
    if (len != 4 + 256 * (size_t)K) { fprintf(stderr, "64-letter tables only\n"); return 2; }
    int T[64], B[64], CF[64]; for (int d = 0; d < 64; d++) { T[d] = top_(d); B[d] = flipp(bot_(d)); CF[d] = flipc(d); }
    for (int w = 0; w < (1 << 18); w++) {                           /* letters of a, b, c: bits 0-2 x, 3-5 y */
        int l = w >> 12, m = (w >> 6) & 63, r = w & 63, n = __builtin_popcount(l >> 3) + __builtin_popcount(r >> 3) + __builtin_popcount((m >> 3) & 5), y = (m >> 4) & 1;
        OWN[w] = getenv("TWO") && atoi(getenv("TWO")) ? 0 : (uint8_t)((n == 3 || (y && n == 2)) ^ ((m >> 1) & 1));      /* TWO=1: no marks */
    }
    int64_t *off = malloc(8 * (nv + 1)); off[0] = 0; for (int64_t i = 0; i < nv; i++) off[i + 1] = off[i] + deg[i];
    /* the two contexts of row e of vertex i (-1: this pair waits), and how its target lies in the list: 1 as it is, 2 upside down, 3 both */
#define ROW(i, e) const uint64_t q_ = key[i]; const int a_ = (int)(q_ >> 56), b_ = (int)((q_ >> 50) & 63), c_ = cc[e] & 63, ow_ = OWN[(a_ << 12) | (b_ << 6) | c_]; \
        const int64_t k0 = (int64_t)((q_ >> 25) & 0x1FFFFFF), q0 = (int64_t)(q_ & 0x1FFFFFF); const int st = (blk[i] >> 30 & 1) && (cc[e] & 64), sb = !st && (blk[i] >> 31) && (cc[e] & 128); \
        const int64_t x = sb ? -1 : k0 * 64 + (st ? c_ : (T[c_] | ((cc[e] >> 6) & 1) << 4 | ow_ << 5)), y = st ? -1 : q0 * 64 + (sb ? c_ : (B[c_] | (cc[e] >> 7) << 4 | ow_ << 5)); \
        const int a2 = st || sb ? a_ : b_, b2 = st || sb ? b_ : c_; const uint64_t k2 = sb ? (uint64_t)k0 : (uint64_t)TAB[x], q2 = st ? (uint64_t)q0 : (uint64_t)TAB[y]; \
        const uint64_t z_ = key[dst[e]]; const int how = (mk(a2, b2, k2, q2) == z_) | (mk(CF[a2], CF[b2], q2, k2) == z_) << 1
    int64_t bad = 0;
    if (argc > 4) {
        uint8_t *lab = rd(argv[2], "", &len), *m = calloc(nv, 1); int64_t *cost = calloc(K, 8);
        if (len != 64 * (size_t)K) { fprintf(stderr, "bad LAB\n"); return 2; }
        for (int pass = 0; pass < 4; pass++) {                       /* a pair that waits keeps its class: at most three silent steps of the other in a row matter */
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:bad)
        for (int64_t i = 0; i < nv; i++) for (int64_t e = off[i]; e < off[i + 1]; e++) {
            ROW(i, e); if (!how) { bad++; continue; }
            if (pass && !st && !sb) continue;
            const uint8_t own = pass ? __atomic_load_n(&m[i], __ATOMIC_RELAXED) : 0;
            const uint8_t lp = x < 0 ? own & 7 : (uint8_t)(1 << lab[x]), lq = y < 0 ? own >> 3 : (uint8_t)(1 << lab[y]), v = (uint8_t)((how & 1 ? lp | lq << 3 : 0) | (how & 2 ? lq | lp << 3 : 0));
            if ((__atomic_load_n(&m[dst[e]], __ATOMIC_RELAXED) & v) != v) __atomic_fetch_or(&m[dst[e]], v, __ATOMIC_RELAXED);
        } }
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
        double l[128] = {0}, s = 0;                                  /* steps of the pairs themselves; what waits is filled in below */
        for (int64_t e = off[i]; e < off[i + 1]; e++) if (mu[e] > 0) {
            ROW(i, e); if (!how) { bad++; continue; }
            s += mu[e];
            if (x >= 0) { l[x & 63] += mu[e]; __atomic_store_n(&has[x], 1, __ATOMIC_RELAXED); }
            if (y >= 0) { l[64 + (y & 63)] += mu[e]; __atomic_store_n(&has[y], 1, __ATOMIC_RELAXED); }
        }
        for (int j = 0; j < 128; j++) L[(size_t)vi[i] * 128 + j] = (float)(l[j] / s);
    }
    if (bad) { fprintf(stderr, "%lld rows do not match their targets\n", (long long)bad); return 2; }
    {   /* behind the waits: L = L0 + the share of the silent steps of the other pair times L at their targets */
        int64_t nw = 0, *wv = malloc(8 * (na + 1)); for (int64_t i = 0; i < nv; i++) if (vi[i] >= 0 && blk[i] >> 30) wv[nw++] = i;
        float *L0 = malloc((size_t)nw * 512 + 4), *L1 = malloc((size_t)nw * 512 + 4);
        for (int64_t j = 0; j < nw; j++) memcpy(L0 + j * 128, L + (size_t)vi[wv[j]] * 128, 512);
        for (int pass = 0; pass < 5; pass++) {
#pragma omp parallel for schedule(dynamic, 4096)
            for (int64_t j = 0; j < nw; j++) {
                const int64_t i = wv[j]; double s = 0, l[128] = {0};
                for (int64_t e = off[i]; e < off[i + 1]; e++) if (mu[e] > 0) {
                    ROW(i, e); s += mu[e]; if ((!st && !sb) || vi[dst[e]] < 0) continue;
                    const float *t = L + (size_t)vi[dst[e]] * 128; const double w = how == 3 ? 0.5 * mu[e] : mu[e]; const int o = st ? 64 : 0;      /* the pair that waits: its half of t, the other half if upside down */
                    for (int h = 0; h < 64; h++) l[o + h] += (how & 1 ? w * t[o + h] : 0) + (how & 2 ? w * t[64 - o + h] : 0);
                }
                for (int h = 0; h < 128; h++) L1[j * 128 + h] = (float)(L0[j * 128 + h] + l[h] / s);
            }
            for (int64_t j = 0; j < nw; j++) memcpy(L + (size_t)vi[wv[j]] * 128, L1 + j * 128, 512);
        }
        free(L0); free(L1); free(wv);
    }
    int64_t n = 0; for (int64_t j = 0; j < 64 * K; j++) n += has[j];
    int64_t *ctx = malloc(8 * n + 8); int32_t *at = malloc(4 * 64 * (size_t)K); n = 0;
    for (int64_t j = 0; j < 64 * K; j++) if (has[j]) { ctx[n] = j; at[j] = (int32_t)n++; }
    double *M = calloc((size_t)n * 64 + 1, 8), lost = 0;
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:lost)
    for (int64_t i = 0; i < nv; i++) if (vi[i] >= 0) for (int64_t e = off[i]; e < off[i + 1]; e++) if (mu[e] > 0) {
        if (vi[dst[e]] < 0) { lost += mu[e]; continue; }                 /* the dual is stationary only up to the solver's tolerance */
        ROW(i, e); const float *l = L + (size_t)vi[dst[e]] * 128; const double w = how == 3 ? 0.5 * mu[e] : mu[e];
        double *mx = x < 0 ? NULL : M + (size_t)at[x] * 64, *my = y < 0 ? NULL : M + (size_t)at[y] * 64;
        for (int h = 0; h < 64; h++) {
            const double u = (how & 1 ? w * l[h] : 0) + (how & 2 ? w * l[64 + h] : 0), v = (how & 1 ? w * l[64 + h] : 0) + (how & 2 ? w * l[h] : 0);
            if (mx && u > 0) {
#pragma omp atomic
                mx[h] += u; }
            if (my && v > 0) {
#pragma omp atomic
                my[h] += v; }
        }
    }
    fprintf(stderr, "%lld contexts with mass, %lld of %lld vertices; %.1e of the mass leads to vertices without\n", (long long)n, (long long)na, (long long)nv, lost);
    wr(argv[3], "ctx", ctx, 8, n); wr(argv[3], "m", M, 8, 64 * n);
    return 0;
}

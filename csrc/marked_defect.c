/* Two-step masses of the dual on marked strips (csrc/marked_orbits.c), for search/marked_split.py (2026-12-27): csrc/orbit_defect.c for 64 letters, on the contexts that carry mass only.

   For every context (state s, letter g) of a row pair with positive mass and every next letter g': M[n][g'] = the mass of "a row pair in state s reads g and then g'", over top pairs and
   bottom pairs (read upside down).  usage: marked_defect PRE MU OUT       MU: float32 per row; OUT.ctx (int64, s * 64 + g, increasing), OUT.m (float64, n x 64)
   Silent steps (2026-12-28; bits 30 and 31 of .blk, csrc/marked_orbits.c): the pair that steps has the context (state, number of the step), the other one waits; what it does next is looked up
   behind the wait.
   With LAB (uint8 per context, K * 64) in place of MU:  marked_defect PRE LAB OUT count     OUT (int64 K): rows added by splitting each state alone.
   ... count MAP (2026-12-30): PRE is the graph before a merge of its states, LAB and OUT belong to the merged states.  MAP.state (int32, the merged state of every state), MAP.key (uint64, the merged vertices),
   MAP.at (uint32) and MAP.up (uint8): the merged vertex of every vertex and whether it lies there upside down.  A merged vertex counts with the largest number of rows of those above it.

   The rows (2026-12-30): 5 bytes each in two files, read once by pieces with pread.  They were mapped before, and MU was a file with holes of 4 bytes a row: with 4.9e9 rows on scratch the masses took 700 s, nearly all of it
   waiting for pages, for the sake of 2e7 rows with a multiplier.  Now only those are kept (Row below), and in count mode only the silent ones, which the later passes read again.
   MU may be given as MU.at (int64, increasing: places) and MU.val (float32); then MU itself is not looked at. */
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <omp.h>
#include "marked_targets.c"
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
/* the pieces of the rows: f is called by many threads for rows [e0, e1) with their bytes */
static int FC, FD; static int64_t NE, *off, nv; static Tg TG;              /* FD < 0: there is no file of targets, they are worked out */
static void must(int fd, void *p, size_t n, size_t at, const char *what) { while (n) { const ssize_t r = pread(fd, p, n, (off_t)at); if (r <= 0) { fprintf(stderr, "short %s\n", what); exit(2); } p = (char *)p + r; n -= (size_t)r; at += (size_t)r; } }
static void open_rows(const char *pre) {
    char nm[4096]; struct stat a, b; snprintf(nm, sizeof nm, "%s.c", pre); FC = open(nm, O_RDONLY); snprintf(nm, sizeof nm, "%s.dst", pre); FD = open(nm, O_RDONLY);
    if (FC < 0 || fstat(FC, &a) || a.st_size != NE || (FD >= 0 && (fstat(FD, &b) || b.st_size != 4 * NE))) { fprintf(stderr, "bad rows of %s\n", pre); exit(2); }
}
static void *whole(const char *pre, const char *ext, size_t *n) {      /* a file in memory, read by several threads */
    char nm[4096]; snprintf(nm, sizeof nm, "%s.%s", pre, ext); const int fd = open(nm, O_RDONLY); struct stat st; if (fd < 0 || fstat(fd, &st)) { fprintf(stderr, "cannot read %s\n", nm); exit(2); }
    const size_t len = (size_t)st.st_size, B = 1 << 24; char *p = malloc(len + 8); if (!p) { fprintf(stderr, "out of memory\n"); exit(2); }
#pragma omp parallel for schedule(dynamic)
    for (size_t a = 0; a < len; a += B) must(fd, p + a, len - a < B ? len - a : B, a, nm);
    close(fd); if (n) *n = len; return p;
}
static uint32_t to(int64_t i, uint8_t by) { const int64_t x = tg_target(TG, TG.key[i], TG.blk[i], by); if (x < 0) { fprintf(stderr, "a row leads to no vertex\n"); exit(2); } return (uint32_t)x; }
typedef struct { int64_t i; uint32_t dst; float mu; uint8_t c; } Row;     /* a row that is kept: source, target, multiplier, byte */
#define PIECE (1 << 22)                                                    /* vertices are cut so that a piece has about this many rows */
static inline uint64_t mk(int a, int b, uint64_t k, uint64_t q) { return ((uint64_t)a << 56) | ((uint64_t)b << 50) | (k << 25) | q; }
static uint8_t OWN[1 << 18];
int main(int argc, char **argv) {
    if (argc < 4) return 2;
    size_t len; int64_t *meta = whole(argv[1], "meta", NULL); nv = meta[0]; NE = meta[1];
    uint64_t *key = whole(argv[1], "key", NULL); uint16_t *deg = whole(argv[1], "deg", NULL); uint32_t *blk = whole(argv[1], "blk", NULL);
    int32_t *tab0 = whole(argv[1], "tab", &len); const int64_t K = tab0[0]; const int32_t *TAB = tab0 + 1; open_rows(argv[1]);
    if (len != 4 + 256 * (size_t)K) { fprintf(stderr, "64-letter tables only\n"); return 2; }
    int T[64], B[64], CF[64]; for (int d = 0; d < 64; d++) { T[d] = top_(d); B[d] = flipp(bot_(d)); CF[d] = flipc(d); }
    for (int w = 0; w < (1 << 18); w++) {                           /* letters of a, b, c: bits 0-2 x, 3-5 y */
        int l = w >> 12, m = (w >> 6) & 63, r = w & 63, n = __builtin_popcount(l >> 3) + __builtin_popcount(r >> 3) + __builtin_popcount((m >> 3) & 5), y = (m >> 4) & 1;
        OWN[w] = (uint8_t)((n == 3 || (y && n == 2)) ^ ((m >> 1) & 1));
    }
    if (FD < 0) {
        static uint8_t t8[64], b8[64], f8[64]; uint32_t *run = malloc(128 * (size_t)K); for (int d = 0; d < 64; d++) { t8[d] = (uint8_t)T[d]; b8[d] = (uint8_t)B[d]; f8[d] = (uint8_t)CF[d]; }
        if (!run || target_runs(nv, key, K, run)) { fprintf(stderr, "no targets for %s\n", argv[1]); return 2; }
        TG = (Tg){key, blk, NULL, TAB, run, t8, b8, f8, OWN};
    }
    off = malloc(8 * (nv + 1)); off[0] = 0; for (int64_t i = 0; i < nv; i++) off[i + 1] = off[i] + deg[i];
    if (off[nv] != NE) { fprintf(stderr, "degrees and rows do not match\n"); return 2; }
    int64_t np = 0, *cut = malloc(8 * (NE / PIECE + 3)); for (int64_t i = 0; i < nv; i++) if (!i || off[i + 1] - off[cut[np - 1]] > PIECE) cut[np++] = i;      /* pieces [cut[p], cut[p + 1]) of vertices */
    cut[np] = nv;
    /* the two contexts of a row of vertex i with byte cb and target t (-1: this pair waits), and how its target lies in the list: 1 as it is, 2 upside down, 3 both */
    const int32_t *pi = NULL; const uint64_t *mkey = NULL; const uint32_t *vat = NULL; const uint8_t *vup = NULL; int64_t nmv = nv, KM = K;
#define PI(k) (uint64_t)(pi ? pi[k] : (k))
#define CTX(x) ((size_t)PI((x) >> 6) << 6 | ((x) & 63))
#define AT(i) (pi ? vat[i] : (uint32_t)(i))
#define ROW(i, cb, t) const uint64_t q_ = key[i]; const int a_ = (int)(q_ >> 56), b_ = (int)((q_ >> 50) & 63), c_ = (cb) & 63, ow_ = OWN[(a_ << 12) | (b_ << 6) | c_]; \
        const int64_t k0 = (int64_t)((q_ >> 25) & 0x1FFFFFF), q0 = (int64_t)(q_ & 0x1FFFFFF); const int st = (blk[i] >> 30 & 1) && ((cb) & 64), sb = !st && (blk[i] >> 31) && ((cb) & 128); \
        const int64_t x = sb ? -1 : k0 * 64 + (st ? c_ : (T[c_] | (((cb) >> 6) & 1) << 4 | ow_ << 5)), y = st ? -1 : q0 * 64 + (sb ? c_ : (B[c_] | ((cb) >> 7) << 4 | ow_ << 5)); \
        const int a2 = st || sb ? a_ : b_, b2 = st || sb ? b_ : c_; const uint64_t k2 = PI(sb ? k0 : TAB[x]), q2 = PI(st ? q0 : TAB[y]); \
        const uint64_t z_ = pi ? mkey[vat[t]] : key[t]; const int how = (mk(a2, b2, k2, q2) == z_) | (mk(CF[a2], CF[b2], q2, k2) == z_) << 1
    int64_t bad = 0;
    if (argc > 4) {
        if (argc > 5) {
            size_t a, b, c, d; pi = whole(argv[5], "state", &a); mkey = whole(argv[5], "key", &b); vat = whole(argv[5], "at", &c); vup = whole(argv[5], "up", &d); nmv = (int64_t)(b / 8); KM = 0;
            if (a != 4 * (size_t)K || c != 4 * (size_t)nv || d != (size_t)nv) { fprintf(stderr, "bad MAP\n"); return 2; }
            for (int64_t k = 0; k < K; k++) if (pi[k] >= KM) KM = pi[k] + 1;
        }
        uint8_t *lab = rd(argv[2], "", &len), *m = calloc(nmv, 1); int64_t *cost = calloc(KM, 8);
        if (len != 64 * (size_t)KM) { fprintf(stderr, "bad LAB\n"); return 2; }
        Row **sil = calloc(np, sizeof *sil); int64_t *ns = calloc(np, 8);
#define MARK(i, cb, t, OWNCLASS) \
            ROW(i, cb, t); if (!how) { bad++; continue; } \
            const uint8_t own = OWNCLASS, lp = x < 0 ? own & 7 : (uint8_t)(1 << lab[CTX(x)]), lq = y < 0 ? own >> 3 : (uint8_t)(1 << lab[CTX(y)]), v = (uint8_t)((how & 1 ? lp | lq << 3 : 0) | (how & 2 ? lq | lp << 3 : 0)); \
            const uint32_t mt_ = AT(t); if ((__atomic_load_n(&m[mt_], __ATOMIC_RELAXED) & v) != v) __atomic_fetch_or(&m[mt_], v, __ATOMIC_RELAXED)
#pragma omp parallel reduction(+:bad)
        {
            uint8_t *cc = malloc(PIECE + 65536); uint32_t *dd = malloc(4 * ((size_t)PIECE + 65536));
#pragma omp for schedule(dynamic)
            for (int64_t p = 0; p < np; p++) {
                const int64_t e0 = off[cut[p]], n = off[cut[p + 1]] - e0; must(FC, cc, n, e0, "c"); if (FD >= 0) must(FD, dd, 4 * n, 4 * e0, "dst");
                int64_t k = 0; for (int64_t i = cut[p]; i < cut[p + 1]; i++) if (blk[i] >> 30) for (int64_t e = off[i] - e0; e < off[i + 1] - e0; e++) k += ((blk[i] >> 30 & 1) && (cc[e] & 64)) || ((blk[i] >> 31) && (cc[e] & 128));
                Row *q = sil[p] = malloc(sizeof(Row) * (k + 1)); ns[p] = k; k = 0;
                for (int64_t i = cut[p]; i < cut[p + 1]; i++) for (int64_t e = off[i] - e0; e < off[i + 1] - e0; e++) {
                    if (FD < 0) dd[e] = to(i, cc[e]);
                    if (((blk[i] >> 30 & 1) && (cc[e] & 64)) || ((blk[i] >> 31) && (cc[e] & 128))) q[k++] = (Row){i, dd[e], 0, cc[e]};
                    MARK(i, cc[e], dd[e], 0);
                }
            }
            free(cc); free(dd);
        }
        for (int pass = 1; pass < 4; pass++)                         /* a pair that waits keeps its class: at most three silent steps of the other in a row matter */
#pragma omp parallel for schedule(dynamic) reduction(+:bad)
            for (int64_t p = 0; p < np; p++) for (int64_t k = 0; k < ns[p]; k++) { const Row *w = sil[p] + k; const uint8_t c_l = __atomic_load_n(&m[AT(w->i)], __ATOMIC_RELAXED), c_o = pi && vup[w->i] ? (uint8_t)(c_l >> 3 | (c_l & 7) << 3) : c_l; MARK(w->i, w->c, w->dst, c_o); }
        if (bad) { fprintf(stderr, "%lld rows do not match their targets\n", (long long)bad); return 2; }
        const uint64_t *vk = pi ? mkey : key; uint16_t *dm = deg;
        if (pi) { dm = calloc(nmv + 1, 2); for (int64_t i = 0; i < nv; i++) if (deg[i] > dm[vat[i]]) dm[vat[i]] = deg[i]; }
        for (int64_t i = 0; i < nmv; i++) {
            const int x = __builtin_popcount(m[i] & 7), y = __builtin_popcount(m[i] >> 3);
            if (x > 1) cost[(vk[i] >> 25) & 0x1FFFFFF] += (int64_t)(x - 1) * dm[i];
            if (y > 1) cost[vk[i] & 0x1FFFFFF] += (int64_t)(y - 1) * dm[i];
        }
        wr(argv[3], "", cost, 8, KM); return 0;
    }
    /* the rows with a multiplier, in their order */
    char nm[4096]; snprintf(nm, sizeof nm, "%s.at", argv[2]); struct stat sst; int64_t nr = 0; Row *R; int64_t *at_ = NULL; float *val = NULL;
    if (!stat(nm, &sst)) { at_ = whole(argv[2], "at", &len); nr = (int64_t)(len / 8); val = whole(argv[2], "val", &len); if (len != 4 * (size_t)nr) { fprintf(stderr, "bad MU\n"); return 2; } }
    else {
        float *mu = rd(argv[2], "", &len); if (len != 4 * (size_t)NE) { fprintf(stderr, "bad MU\n"); return 2; }
        for (int64_t e = 0; e < NE; e++) nr += mu[e] > 0;
        at_ = malloc(8 * nr + 8); val = malloc(4 * nr + 4); nr = 0; for (int64_t e = 0; e < NE; e++) if (mu[e] > 0) { at_[nr] = e; val[nr++] = mu[e]; }
        munmap(mu, len);
    }
    for (int64_t k = 0; k < nr; k++) if (at_[k] < 0 || at_[k] >= NE || (k && at_[k] <= at_[k - 1]) || !(val[k] > 0)) { fprintf(stderr, "bad MU\n"); return 2; }
    R = malloc(sizeof(Row) * (nr + 1)); int64_t *kp = malloc(8 * (np + 1)); kp[0] = 0;
    for (int64_t p = 0, k = 0; p < np; p++) { while (k < nr && at_[k] < off[cut[p + 1]]) k++; kp[p + 1] = k; }
#pragma omp parallel
    {
        uint8_t *cc = malloc(PIECE + 65536); uint32_t *dd = malloc(4 * ((size_t)PIECE + 65536));
#pragma omp for schedule(dynamic)
        for (int64_t p = 0; p < np; p++) if (kp[p + 1] > kp[p]) {
            const int64_t e0 = off[cut[p]], n = off[cut[p + 1]] - e0; must(FC, cc, n, e0, "c"); if (FD >= 0) must(FD, dd, 4 * n, 4 * e0, "dst");
            for (int64_t k = kp[p], i = cut[p]; k < kp[p + 1]; k++) { while (off[i + 1] <= at_[k]) i++; const int64_t e = at_[k] - e0; R[k] = (Row){i, FD >= 0 ? dd[e] : to(i, cc[e]), val[k], cc[e]}; }
        }
        free(cc); free(dd);
    }
    free(at_); free(val); free(kp);
    /* vertices and contexts with mass */
    int32_t *vi = malloc(4 * nv); int64_t na = 0; uint8_t *has = calloc(64 * (size_t)K, 1); for (int64_t i = 0; i < nv; i++) vi[i] = -1;
    int64_t *vr = malloc(8 * (nr + 1)); for (int64_t k = 0; k < nr; k++) if (!k || R[k].i != R[k - 1].i) { vi[R[k].i] = (int32_t)na; vr[na++] = k; } vr[na] = nr;      /* rows of the a-th vertex with mass: R[vr[a]] to R[vr[a + 1] - 1] */
    float *L = calloc((size_t)na * 128 + 1, 4);
#pragma omp parallel for schedule(dynamic, 4096) reduction(+:bad)
    for (int64_t a = 0; a < na; a++) {
        double l[128] = {0}, s = 0;                                  /* steps of the pairs themselves; what waits is filled in below */
        for (const Row *w = R + vr[a]; w < R + vr[a + 1]; w++) {
            ROW(w->i, w->c, w->dst); if (!how) { bad++; continue; }
            s += w->mu;
            if (x >= 0) { l[x & 63] += w->mu; __atomic_store_n(&has[x], 1, __ATOMIC_RELAXED); }
            if (y >= 0) { l[64 + (y & 63)] += w->mu; __atomic_store_n(&has[y], 1, __ATOMIC_RELAXED); }
        }
        for (int j = 0; j < 128; j++) L[(size_t)a * 128 + j] = (float)(l[j] / s);
    }
    if (bad) { fprintf(stderr, "%lld rows do not match their targets\n", (long long)bad); return 2; }
    {   /* behind the waits: L = L0 + the share of the silent steps of the other pair times L at their targets */
        int64_t nw = 0, *wv = malloc(8 * (na + 1)); for (int64_t a = 0; a < na; a++) if (blk[R[vr[a]].i] >> 30) wv[nw++] = a;
        float *L0 = malloc((size_t)nw * 512 + 4), *L1 = malloc((size_t)nw * 512 + 4);
        for (int64_t j = 0; j < nw; j++) memcpy(L0 + j * 128, L + (size_t)wv[j] * 128, 512);
        for (int pass = 0; pass < 5; pass++) {
#pragma omp parallel for schedule(dynamic, 1024)
            for (int64_t j = 0; j < nw; j++) {
                double s = 0, l[128] = {0};
                for (const Row *u = R + vr[wv[j]]; u < R + vr[wv[j] + 1]; u++) {
                    ROW(u->i, u->c, u->dst); s += u->mu; if ((!st && !sb) || vi[u->dst] < 0) continue;
                    const float *t = L + (size_t)vi[u->dst] * 128; const double w = how == 3 ? 0.5 * u->mu : u->mu; const int o = st ? 64 : 0;      /* the pair that waits: its half of t, the other half if upside down */
                    for (int h = 0; h < 64; h++) l[o + h] += (how & 1 ? w * t[o + h] : 0) + (how & 2 ? w * t[64 - o + h] : 0);
                }
                for (int h = 0; h < 128; h++) L1[j * 128 + h] = (float)(L0[j * 128 + h] + l[h] / s);
            }
            for (int64_t j = 0; j < nw; j++) memcpy(L + (size_t)wv[j] * 128, L1 + j * 128, 512);
        }
        free(L0); free(L1); free(wv);
    }
    int64_t n = 0; for (int64_t j = 0; j < 64 * K; j++) n += has[j];
    int64_t *ctx = malloc(8 * n + 8); int32_t *at = malloc(4 * 64 * (size_t)K); n = 0;
    for (int64_t j = 0; j < 64 * K; j++) if (has[j]) { ctx[n] = j; at[j] = (int32_t)n++; }
    double *M = calloc((size_t)n * 64 + 1, 8), lost = 0;
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:lost)
    for (int64_t k = 0; k < nr; k++) {
        const Row *r = R + k; if (vi[r->dst] < 0) { lost += r->mu; continue; }                 /* the dual is stationary only up to the solver's tolerance */
        ROW(r->i, r->c, r->dst); const float *l = L + (size_t)vi[r->dst] * 128; const double w = how == 3 ? 0.5 * r->mu : r->mu;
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

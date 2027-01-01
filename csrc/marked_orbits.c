/* The step graph of a strip programme with a third generation, for every period (2026-12-27; ROADMAP P.1, [AP] section 5).

   Strips of three rows of (x, y), y = F(x), read by columns a', a, b, c.  A cell carries the mark m = 1 if F(F(x)) != x there, so z = F(y) = x xor m is known where the marks are.
   The mark of the middle cell of column b is decided by the window (a, b, c); those of the outer cells are guessed (mp above, mq below) and tied to the neighbouring strips by phi.
   So a letter of a row pair is e = g | mo << 4 | mi << 5: g as in csrc/implicit_orbits.c (bit 0 outer, 1 inner row of x, 2, 3 the same of y), mo, mi the marks of the outer and the
   inner cell of the column BEFORE.  The bottom row pair is read upside down by the same table.
   When c is read, x, y and the marks of the block (a', a, b) are known, and the step is allowed only if (y, z) on that block is a window of the set too.
   Every state must know its last three letters (LAST; the marks of the oldest are not used).

   Vertices (a, b, k, q), one per orbit of the vertical flip, k and q the states of the top pair and of the bottom pair.  Seeds: every window (a', a, b) of the set with every choice of
   marks on a' and a, read from state 0; vertices without a predecessor or a successor are removed again and again.  The table must be total or reject (-1).

   input: WL (262144 bytes, WL[l << 12 | m << 6 | r] = 1 for the windows of the set); TAB (int32 K, int32 K * 64); LAST (int32 K); OUT prefix.
   output: OUT.meta (int64 nv, ne), OUT.key (uint64: a(6) b(6) k(25) q(25)), OUT.deg (uint16), OUT.c (uint8: c | mp << 6 | mq << 7), OUT.dst (int32), OUT.blk (uint32 per vertex:
   letters of a', a, b (18 bits), marks of a' (3 bits: rows -1, 0, 1), marks of a (3)), OUT.used (uint8 per state: read on the way from a seed or by a vertex).  With the marks of b, a row's block is blk << 3 | mp | own << 1 | mq << 2.
   Silent steps (2026-12-27): bit 20 of LAST marks a state that reads no marked letter (a sea state) or no letter at all, and may step without reading: its table entries at the letters 48, 51
   and 60 (both marks, their own flips) are the targets.  Such a row stays at (a, b, .., ..), has no window term, and the byte 64 | letter (the top pair steps) or 128 | letter (the bottom pair).
   OUT.blk has bit 30 / 31 set if the top / bottom pair of the vertex is in such a state.
   usage: marked_orbits WL TAB LAST OUT [LOG2CAP] [count] */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <omp.h>
#define EMPTY UINT64_MAX
static uint8_t WL[1 << 18], OWN[1 << 18];
static int32_t K, *TAB, *LAST;
static int TOP[64], BOT[64], CF[64];
static uint64_t *KEYS, CAP, MASK;
static uint32_t *ID;

static int top_(int d) { int r = 0; for (int rr = -1; rr <= 0; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << ((rr + 1) + 2 * t); return r; }
static int bot_(int d) { int r = 0; for (int rr = 0; rr <= 1; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << (rr + 2 * t); return r; }
static int flip3(int x) { return ((x & 1) << 2) | (x & 2) | ((x >> 2) & 1); }
static int flipp(int g) { return ((g & 5) << 1) | ((g >> 1) & 5); }
static int flipc(int d) { return flip3(d & 7) | (flip3(d >> 3) << 3); }
static inline uint64_t mk(int a, int b, uint64_t k, uint64_t q) { return ((uint64_t)a << 56) | ((uint64_t)b << 50) | (k << 25) | q; }
static inline uint64_t canon(int a, int b, int32_t k, int32_t q) { uint64_t m = mk(a, b, k, q), x = mk(CF[a], CF[b], q, k); return x < m ? x : m; }
static inline uint64_t hsh(uint64_t key) { return (key * 0x9E3779B97F4A7C15ULL) >> 7; }
static inline int insert(uint64_t key) {
    uint64_t h = hsh(key) & MASK;
    for (;;) {
        uint64_t cur = __atomic_load_n(&KEYS[h], __ATOMIC_RELAXED);
        if (cur == key) return 0;
        if (cur == EMPTY) { if (__atomic_compare_exchange_n(&KEYS[h], &cur, key, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return 1; if (cur == key) return 0; }
        h = (h + 1) & MASK;
    }
}
static inline uint32_t find(uint64_t key) {
    uint64_t h = hsh(key) & MASK;
    while (KEYS[h] != key) { if (KEYS[h] == EMPTY) { fprintf(stderr, "missing vertex\n"); exit(2); } h = (h + 1) & MASK; }
    return ID[h];
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static int cmp64(const void *a, const void *b) { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y; }
static void radix(uint64_t *a, uint64_t n) {                       /* parallel LSD radix sort of 62-bit keys, 11 bits a pass; 6 passes, so the result is back in a */
    if (n < 100000) { qsort(a, n, 8, cmp64); return; }
    uint64_t *b = malloc(8 * n); int nt = omp_get_max_threads();
    uint64_t *cnt = malloc(8 * (size_t)nt * 2048);
    for (int sh = 0; sh < 62; sh += 11) {
        memset(cnt, 0, 8 * (size_t)nt * 2048);
#pragma omp parallel num_threads(nt)
        { int t = omp_get_thread_num(); uint64_t lo = n * t / nt, hi = n * (t + 1) / nt, *c = cnt + (size_t)t * 2048; for (uint64_t i = lo; i < hi; i++) c[(a[i] >> sh) & 2047]++; }
        uint64_t s = 0;
        for (int d = 0; d < 2048; d++) for (int t = 0; t < nt; t++) { uint64_t x = cnt[(size_t)t * 2048 + d]; cnt[(size_t)t * 2048 + d] = s; s += x; }
#pragma omp parallel num_threads(nt)
        { int t = omp_get_thread_num(); uint64_t lo = n * t / nt, hi = n * (t + 1) / nt, *c = cnt + (size_t)t * 2048; for (uint64_t i = lo; i < hi; i++) b[c[(a[i] >> sh) & 2047]++] = a[i]; }
        uint64_t *x = a; a = b; b = x;
    }
    free(b); free(cnt);
}
#define UNPACK(key) int a_ = (int)((key) >> 56), b_ = (int)(((key) >> 50) & 63); int32_t k_ = (int32_t)(((key) >> 25) & 0x1FFFFFF), q_ = (int32_t)((key) & 0x1FFFFFF)

/* the block (a', a, b) with the marks of a' and a: 24 bits.  Letters e: g = bits 0-3, marks of the column before = bits 4, 5 */
static inline uint32_t block(int a, int b, int32_t k, int32_t q) {
    int t = LAST[k], u = LAST[q], t2 = (t >> 12) & 15, u2 = (u >> 12) & 15, t1 = (t >> 6) & 63, u1 = (u >> 6) & 63, t0 = t & 63, u0 = u & 63;
    const uint32_t fl = (uint32_t)((t >> 20) & 1) << 30 | (uint32_t)((u >> 20) & 1) << 31;
    int x = (t2 & 1) | (t2 & 2) | ((u2 & 1) << 2), y = ((t2 >> 2) & 1) | ((t2 >> 2) & 2) | (((u2 >> 2) & 1) << 2);
    int ap = x | y << 3, m1 = ((t1 >> 4) & 1) | ((t1 >> 5) & 1) << 1 | ((u1 >> 4) & 1) << 2, m0 = ((t0 >> 4) & 1) | ((t0 >> 5) & 1) << 1 | ((u0 >> 4) & 1) << 2;
    return (uint32_t)(((ap << 12) | (a << 6) | b) << 6 | m1 << 3 | m0) | fl;
}
static inline int nextwin(uint32_t blk, int m) {                   /* the window (y, z) on the block, z = x xor marks; m: the marks of b */
    int ap = (blk >> 18) & 63, a = (blk >> 12) & 63, b = (blk >> 6) & 63, m2 = (blk >> 3) & 7, m1 = blk & 7;
#define NX(d, m) (((d) >> 3) | ((((d) & 7) ^ (m)) << 3))
    return (NX(ap, m2) << 12) | (NX(a, m1) << 6) | NX(b, m);
}
/* the allowed steps of a vertex: runs the body with to_ (key of the target), by_ (byte of the row), m (marks of b; -1 for a silent step) */
#define STEPS(key, ...) do { UNPACK(key); const uint8_t *wl = WL + ((a_ << 12) | (b_ << 6)), *ow = OWN + ((a_ << 12) | (b_ << 6)); const uint32_t blk = block(a_, b_, k_, q_); \
    const int fk = (blk >> 30) & 1, fq = blk >> 31; \
    for (int m = 0; m < 8; m++) { if ((fk && (m & 3)) || (fq && (m & 6)) || !WL[nextwin(blk, m)]) continue; const int mp = m & 1, own = (m >> 1) & 1, mq = m >> 2; \
        for (int c = 0; c < 64; c++) if (wl[c] && ow[c] == own) { \
            const int32_t k2 = TAB[(size_t)k_ * 64 + (TOP[c] | mp << 4 | own << 5)], q2 = TAB[(size_t)q_ * 64 + (BOT[c] | mq << 4 | own << 5)]; \
            if (k2 < 0 || q2 < 0) continue; const uint64_t to_ = canon(b_, c, k2, q2); const uint8_t by_ = (uint8_t)(c | mp << 6 | mq << 7); (void)to_; (void)by_; __VA_ARGS__ } } \
    for (int z = 0; z < 6; z++) { static const int SIL[3] = {48, 51, 60}; const int l = SIL[z % 3], low = z >= 3, m = -1; if (!(low ? fq : fk)) continue; \
        const int32_t n2 = TAB[(size_t)(low ? q_ : k_) * 64 + l]; if (n2 < 0) continue; \
        const uint64_t to_ = low ? canon(a_, b_, k_, n2) : canon(a_, b_, n2, q_); const uint8_t by_ = (uint8_t)(l | (low ? 128 : 64)); (void)to_; (void)by_; (void)m; __VA_ARGS__ } } while (0)

static void wr(const char *pre, const char *ext, const void *p, size_t sz, uint64_t n) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s.%s", pre, ext);
    FILE *f = fopen(nm, "wb"); if (!f || fwrite(p, sz, n, f) != n || fclose(f)) { fprintf(stderr, "cannot write %s\n", nm); exit(2); }
}
static void *rd(const char *nm, size_t len) { FILE *f = fopen(nm, "rb"); void *p = malloc(len); if (!f || !p || fread(p, 1, len, f) != len || fclose(f)) { fprintf(stderr, "cannot read %s\n", nm); exit(2); } return p; }
static int bycell(int r, int c, int l, int m, int rr, int gen) { int d = c == 0 ? l : c == 1 ? m : rr; return (d >> (r + 3 * gen)) & 1; }

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: marked_orbits WL TAB LAST OUT [LOG2CAP] [count]\n"); return 2; }
    const double t0 = now();
    memcpy(WL, rd(argv[1], sizeof WL), sizeof WL);
    { FILE *f = fopen(argv[2], "rb"); if (!f || fread(&K, 4, 1, f) != 1 || K >= (1 << 25)) { fprintf(stderr, "bad TAB\n"); return 2; }
      TAB = malloc(256 * (size_t)K); if (fread(TAB, 256, K, f) != (size_t)K) { fprintf(stderr, "short TAB\n"); return 2; } fclose(f); }
    LAST = rd(argv[3], 4 * (size_t)K);
    const int only = argc > 6;
    for (int d = 0; d < 64; d++) { TOP[d] = top_(d); BOT[d] = flipp(bot_(d)); CF[d] = flipc(d); }
    for (int w = 0; w < (1 << 18); w++) {
        const int l = w >> 12, m = (w >> 6) & 63, r = w & 63;
        if (WL[w] > 1 || WL[(CF[l] << 12) | (CF[m] << 6) | CF[r]] != WL[w]) { fprintf(stderr, "WL not symmetric\n"); return 2; }
        int n = 0; for (int c = 0; c < 3; c++) for (int i = 0; i < 3; i++) if (c != 1 || i != 1) n += bycell(i, c, l, m, r, 1);
        const int y = bycell(1, 1, l, m, r, 1), z = n == 3 || (y && n == 2);
        OWN[w] = (uint8_t)(z ^ bycell(1, 1, l, m, r, 0));
    }
    const int lg = argc > 5 ? atoi(argv[5]) : 26;
    CAP = 1ULL << lg; MASK = CAP - 1; KEYS = malloc(8 * CAP); if (!KEYS) { fprintf(stderr, "out of memory\n"); return 2; }
#pragma omp parallel for
    for (uint64_t i = 0; i < CAP; i++) KEYS[i] = EMPTY;
    uint8_t *used = calloc(K, 1);
    const uint64_t lim = CAP - CAP / 4; uint64_t nv = 0, *V = malloc(8 * lim);
    for (int w = 0; w < (1 << 18); w++) if (WL[w]) for (int m = 0; m < 64; m++) {
        const int d[3] = {w >> 12, (w >> 6) & 63, w & 63}, mk_[3] = {0, m >> 3, m & 7};      /* marks read with a', a, b: none, those of a', those of a */
        int32_t k = 0, q = 0;
        for (int j = 0; j < 3 && k >= 0 && q >= 0; j++) { const int o = mk_[j]; k = TAB[(size_t)k * 64 + (TOP[d[j]] | (o & 1) << 4 | ((o >> 1) & 1) << 5)]; q = TAB[(size_t)q * 64 + (BOT[d[j]] | (o >> 2) << 4 | ((o >> 1) & 1) << 5)]; }
        if (k < 0 || q < 0) continue;
        k = q = 0;                                                  /* once more, to note the states on the way */
        for (int j = 0; j < 3; j++) { const int o = mk_[j]; used[k] = used[q] = 1; k = TAB[(size_t)k * 64 + (TOP[d[j]] | (o & 1) << 4 | ((o >> 1) & 1) << 5)]; q = TAB[(size_t)q * 64 + (BOT[d[j]] | (o >> 2) << 4 | ((o >> 1) & 1) << 5)]; }
        const uint64_t c = canon(d[1], d[2], k, q); if (insert(c)) V[nv++] = c;
    }
    uint64_t lo = 0; int level = 0;
    while (lo < nv) {
        const uint64_t hi = nv;
#pragma omp parallel
        {
            uint64_t buf[4096]; int nb = 0;
#define FLUSH do { uint64_t p = __atomic_fetch_add(&nv, nb, __ATOMIC_RELAXED); if (p + nb > lim) { fprintf(stderr, "hash table full; raise LOG2CAP\n"); exit(2); } memcpy(V + p, buf, 8 * (size_t)nb); nb = 0; } while (0)
#pragma omp for schedule(dynamic, 1024)
            for (uint64_t i = lo; i < hi; i++) STEPS(V[i], { if (insert(to_)) { buf[nb++] = to_; if (nb == 4096) FLUSH; } });
            if (nb) FLUSH;
        }
        lo = hi; level++;
    }
    fprintf(stderr, "%llu vertex orbits, %d levels (%.0fs)\n", (unsigned long long)nv, level, now() - t0);
    for (uint64_t i = 0; i < nv; i++) { UNPACK(V[i]); (void)a_; (void)b_; used[k_] = used[q_] = 1; }
    wr(argv[4], "used", used, 1, K);
#ifndef VMAX                                                        /* stored targets are int32 for the programs that read them; where they are worked out (LEAN_ROWS) a number is uint32 everywhere */
#define VMAX (1ULL << 31)
#endif
    if (nv >= 2 * VMAX - 1) { fprintf(stderr, "too many vertices for uint32\n"); return 2; }
    radix(V, nv);
    uint64_t *off = malloc(8 * (nv + 1)); off[0] = 0;
#pragma omp parallel for schedule(dynamic, 16384)
    for (uint64_t i = 0; i < nv; i++) { int n = 0; STEPS(V[i], { n++; }); off[i + 1] = n; }
    for (uint64_t i = 0; i < nv; i++) off[i + 1] += off[i];
    const uint64_t ne = off[nv];
    fprintf(stderr, "%llu edge orbits (%.0fs)\n", (unsigned long long)ne, now() - t0);
    if (only && getenv("SEA")) {                                    /* SEA=file (uint8 per state, a kind 0..3): vertices and rows by the kinds of the two pairs; rows without and with a mark on column b, silent steps */
        uint8_t *sea = rd(getenv("SEA"), K); int64_t N[64] = {0};
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:N[:64])
        for (uint64_t i = 0; i < nv; i++) {
            UNPACK(V[i]); (void)a_; (void)b_; int s0 = sea[k_] & 3, s1 = sea[q_] & 3; if (s0 > s1) { int t = s0; s0 = s1; s1 = t; } const int t = (s0 * 4 + s1) * 4; int64_t x = 0, y = 0, w = 0;
            STEPS(V[i], { if (m > 0) y++; else if (m == 0) x++; else w++; });
            N[t]++; N[t + 1] += x; N[t + 2] += y; N[t + 3] += w;
        }
        for (int t = 0; t < 16; t++) if (N[4 * t]) printf("kinds %d %d: vertices %lld rows without a mark now %lld with %lld silent %lld\n", t / 4, t % 4, (long long)N[4 * t], (long long)N[4 * t + 1], (long long)N[4 * t + 2], (long long)N[4 * t + 3]);
    }
#ifdef PRUNE_HOOK
    if (!only && getenv("LEAN_ROWS") && (double)ne > atof(getenv("LEAN_ROWS"))) {      /* 1 byte a row instead of 5, and no hash table meanwhile: targets are worked out (csrc/marked_target.h) */
        free(KEYS);
        uint8_t *cc = malloc(ne); if (!cc) { fprintf(stderr, "out of memory\n"); return 2; }
#pragma omp parallel for schedule(dynamic, 16384)
        for (uint64_t i = 0; i < nv; i++) { uint64_t e = off[i]; STEPS(V[i], { cc[e++] = by_; }); }
        return PRUNE_HOOK(argv[4], (int64_t)nv, V, off, NULL, cc);
    }
#endif
    if (nv >= VMAX) { fprintf(stderr, "too many vertices for int32\n"); return 2; }
    ID = malloc(4 * CAP);
#pragma omp parallel for schedule(static)
    for (uint64_t i = 0; i < nv; i++) { uint64_t h = hsh(V[i]) & MASK; while (KEYS[h] != V[i]) h = (h + 1) & MASK; ID[h] = (uint32_t)i; }
    if (only) { printf("vertices %llu edges %llu (not trimmed)\n", (unsigned long long)nv, (unsigned long long)ne); return 0; }
    uint32_t *dst = malloc(4 * ne); uint8_t *cc = malloc(ne); if (!dst || !cc) { fprintf(stderr, "out of memory\n"); return 2; }
#pragma omp parallel for schedule(dynamic, 16384)
    for (uint64_t i = 0; i < nv; i++) { uint64_t e = off[i]; STEPS(V[i], { cc[e] = by_; dst[e++] = find(to_); }); }
    free(KEYS); free(ID);
#ifdef PRUNE_HOOK
    return PRUNE_HOOK(argv[4], (int64_t)nv, V, off, dst, cc);              /* csrc/marked_build.c */
#endif
    uint8_t *al = malloc(nv), *in = malloc(nv); memset(al, 1, nv);
    uint64_t na = nv; int round = 0;
    for (;;) {
        memset(in, 0, nv);
#pragma omp parallel for schedule(dynamic, 65536)
        for (uint64_t i = 0; i < nv; i++) if (al[i]) {
            int o = 0; for (uint64_t e = off[i]; e < off[i + 1]; e++) if (__atomic_load_n(&al[dst[e]], __ATOMIC_RELAXED)) { o = 1; __atomic_store_n(&in[dst[e]], 1, __ATOMIC_RELAXED); }
            if (!o) __atomic_store_n(&al[i], 0, __ATOMIC_RELAXED);
        }
        uint64_t n2 = 0;
#pragma omp parallel for reduction(+:n2)
        for (uint64_t i = 0; i < nv; i++) { if (!in[i]) al[i] = 0; n2 += al[i]; }
        round++; if (n2 == na && round > 1) break; na = n2;
    }
    uint32_t *nw = malloc(4 * nv); uint64_t nn = 0, me = 0;
    for (uint64_t i = 0; i < nv; i++) { nw[i] = (uint32_t)nn; nn += al[i]; }
    uint16_t *deg = calloc(nn + 1, 2); uint32_t *blk = malloc(4 * nn + 4);
    for (uint64_t i = 0; i < nv; i++) if (al[i]) {
        const uint64_t s = off[i], t = off[i + 1], m0 = me;
        for (uint64_t e = s; e < t; e++) if (al[dst[e]]) { cc[me] = cc[e]; dst[me++] = nw[dst[e]]; }
        deg[nw[i]] = (uint16_t)(me - m0); { UNPACK(V[i]); blk[nw[i]] = block(a_, b_, k_, q_); } V[nw[i]] = V[i];
    }
    fprintf(stderr, "trimmed in %d rounds: %llu vertices, %llu edges (%.0fs)\n", round, (unsigned long long)nn, (unsigned long long)me, now() - t0);
    const int64_t meta[2] = {(int64_t)nn, (int64_t)me};
    wr(argv[4], "meta", meta, 8, 2); wr(argv[4], "key", V, 8, nn); wr(argv[4], "deg", deg, 2, nn); wr(argv[4], "c", cc, 1, me); wr(argv[4], "dst", dst, 4, me); wr(argv[4], "blk", blk, 4, nn);
    printf("vertices %llu edges %llu\n", (unsigned long long)nn, (unsigned long long)me);
    return 0;
}

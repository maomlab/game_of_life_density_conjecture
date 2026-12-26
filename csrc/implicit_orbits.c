/* The step graph of a strip certificate modulo its symmetries, in compressed form (2026-12-24).

   Same product as csrc/product_build.c / implicit_bf.c (window automaton on the last two column letters times the
   skeleton run on the top and on the bottom row pair), but only the vertices that have read two letters, and one vertex
   per orbit of the group {1, s, v, sv} of search/strip_sym.py (s: generation swap, v: vertical flip).  The bottom row pair is
   read upside down: its state q is the state of the same automaton on the flipped letters.  So the automaton may see only
   one side (e.g. "a row above exists"): the top pair is tested above, the bottom pair below, and v just exchanges the two
   states.  sig_s (the automaton's map for the generation swap) is an input.  Edge orbits are listed as (representative vertex, third letter c); an orbit whose vertex has a
   nontrivial stabilizer may be listed more than once, which does not change an LP with one row per listed edge.
   Vertices without a predecessor or without a successor are removed repeatedly (they lie on no cycle).

   input: WL (262144 bytes, WL[l<<12 | m<<6 | r]); TAB (int32 K, int32 K*16, -1 = reject, state 0 = start);
   SIG (int32 sig_s[K]); OUT prefix.
   output: OUT.meta (int64 nv, ne), OUT.key (uint64 nv: a(6) b(6) p(25) q(25)), OUT.deg (uint8 nv), OUT.c (uint8 ne),
   OUT.dst (int32 ne), edges sorted by source.
   Marked strips (2026-12-25): with a TAB of K*64 entries the letters are g | mu << 4 | nu << 5, WL is 1 for an unmarked and 3 for
   a marked window, and every step also chooses the marks mp of the row above and mq of the row below: OUT.c = c | mp << 6 |
   mq << 7.  The top state reads TOP c with (mp, mark of the window), the bottom one BOT c with (mq, mark of the window).
   usage: implicit_orbits WL TAB SIG OUT [LOG2CAP] */
#define LP(c, w, m) (TOP[c] | (((m) & 1) << 4) | (((w) >> 1) << 5))
#define LQ(c, w, m) (BOT[c] | (((m) >> 1) << 4) | (((w) >> 1) << 5))
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <omp.h>
#define EMPTY UINT64_MAX
static uint8_t WL[1 << 18];
static int32_t K, *TAB, *SS;
static int NL = 16, NM = 1;            /* letters of TAB; marked strips (search/strip_marked.py): 64 letters, 4 guesses per edge */
static int TOP[64], BOT[64], CS[64], CF[64];
static uint64_t *KEYS, CAP, MASK;
static uint32_t *ID;

static int top_(int d) { int r = 0; for (int rr = -1; rr <= 0; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << ((rr + 1) + 2 * t); return r; }
static int bot_(int d) { int r = 0; for (int rr = 0; rr <= 1; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << (rr + 2 * t); return r; }
static int all_periods(void) { const char *e = getenv("ALL_PERIODS"); return e && atoi(e); }   /* pairs (x, F(x)): no exchange of the generations (search/strip_time_lp.py) */
static int swapc(int d) { return all_periods() ? d : ((d & 7) << 3) | ((d >> 3) & 7); }
static int flip3(int x) { return ((x & 1) << 2) | (x & 2) | ((x >> 2) & 1); }
static int flipp(int g) { return ((g & 5) << 1) | ((g >> 1) & 5); }
static int flipc(int d) { return flip3(d & 7) | (flip3(d >> 3) << 3); }
static inline uint64_t mk(int a, int b, uint64_t k, uint64_t kk) { return ((uint64_t)a << 56) | ((uint64_t)b << 50) | (k << 25) | kk; }
static inline uint64_t canon(int a, int b, int32_t k, int32_t kk) {
    uint64_t m = mk(a, b, k, kk), x = mk(CS[a], CS[b], SS[k], SS[kk]);
    if (x < m) m = x;
    int fa = CF[a], fb = CF[b]; int32_t fk = kk, fkk = k;
    x = mk(fa, fb, fk, fkk); if (x < m) m = x;
    x = mk(CS[fa], CS[fb], SS[fk], SS[fkk]); if (x < m) m = x;
    return m;
}
static inline uint64_t hsh(uint64_t key) { return (key * 0x9E3779B97F4A7C15ULL) >> 7; }
static inline int insert(uint64_t key) {            /* 1 if new */
    uint64_t h = hsh(key) & MASK;
    for (;;) {
        uint64_t cur = __atomic_load_n(&KEYS[h], __ATOMIC_RELAXED);
        if (cur == key) return 0;
        if (cur == EMPTY) {
            if (__atomic_compare_exchange_n(&KEYS[h], &cur, key, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return 1;
            if (cur == key) return 0;
        }
        h = (h + 1) & MASK;
    }
}
static inline uint32_t find(uint64_t key) {
    uint64_t h = hsh(key) & MASK;
    while (KEYS[h] != key) { if (KEYS[h] == EMPTY) { fprintf(stderr, "missing vertex\n"); exit(2); } h = (h + 1) & MASK; }
    return ID[h];
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

/* parallel LSD radix sort of 62-bit keys, 11 bits a pass */
static void radix(uint64_t *a, uint64_t n) {
    uint64_t *b = malloc(8 * n); int nt = omp_get_max_threads();
    uint64_t *cnt = malloc(8 * (size_t)nt * 2048);
    for (int sh = 0; sh < 62; sh += 11) {
        memset(cnt, 0, 8 * (size_t)nt * 2048);
#pragma omp parallel num_threads(nt)
        { int t = omp_get_thread_num(); uint64_t lo = n * t / nt, hi = n * (t + 1) / nt, *c = cnt + (size_t)t * 2048;
          for (uint64_t i = lo; i < hi; i++) c[(a[i] >> sh) & 2047]++; }
        uint64_t s = 0;
        for (int d = 0; d < 2048; d++) for (int t = 0; t < nt; t++) { uint64_t x = cnt[(size_t)t * 2048 + d]; cnt[(size_t)t * 2048 + d] = s; s += x; }
#pragma omp parallel num_threads(nt)
        { int t = omp_get_thread_num(); uint64_t lo = n * t / nt, hi = n * (t + 1) / nt, *c = cnt + (size_t)t * 2048;
          for (uint64_t i = lo; i < hi; i++) b[c[(a[i] >> sh) & 2047]++] = a[i]; }
        uint64_t *x = a; a = b; b = x;
    }
    /* 6 passes: an even number, so the result is back in the caller's array */
    free(b); free(cnt);
}
#define UNPACK(key) int a_ = (int)((key) >> 56), b_ = (int)(((key) >> 50) & 63); int64_t k_ = (int64_t)(((key) >> 25) & 0x1FFFFFF), kk_ = (int64_t)((key) & 0x1FFFFFF)

static void wr(const char *pre, const char *ext, const void *p, size_t sz, uint64_t n) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s.%s", pre, ext);
    FILE *f = fopen(nm, "wb");
    if (!f || fwrite(p, sz, n, f) != n || fclose(f)) { fprintf(stderr, "cannot write %s\n", nm); exit(2); }
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: implicit_orbits WL TAB SIG OUT [LOG2CAP]\n"); return 2; }
    double t0 = now();
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(WL, 1, sizeof WL, f) != sizeof WL) { fprintf(stderr, "bad WL\n"); return 2; } fclose(f);
    f = fopen(argv[2], "rb");
    if (!f || fread(&K, 4, 1, f) != 1 || K >= (1 << 25)) { fprintf(stderr, "bad TAB\n"); return 2; }
    { long at = ftell(f); fseek(f, 0, SEEK_END); int64_t n = (ftell(f) - at) / 4; fseek(f, at, SEEK_SET);
      if (n == (int64_t)K * 64) { NL = 64; NM = 4; } else if (n != (int64_t)K * 16) { fprintf(stderr, "bad TAB size\n"); return 2; } }
    TAB = malloc(4 * (size_t)K * NL);
    if (fread(TAB, 4, (size_t)K * NL, f) != (size_t)K * NL) { fprintf(stderr, "short TAB\n"); return 2; } fclose(f);
    SS = malloc(4 * (size_t)K);
    f = fopen(argv[3], "rb");
    if (!f || fread(SS, 4, K, f) != (size_t)K) { fprintf(stderr, "bad SIG\n"); return 2; } fclose(f);
    for (int d = 0; d < 64; d++) { TOP[d] = top_(d); BOT[d] = flipp(bot_(d)); CS[d] = swapc(d); CF[d] = flipc(d); }
    for (int w = 0; w < (1 << 18); w++) if (WL[w]) {      /* the window set must be invariant */
        int l = w >> 12, m = (w >> 6) & 63, r = w & 63;
        if (WL[(CS[l] << 12) | (CS[m] << 6) | CS[r]] != WL[w] || WL[(CF[l] << 12) | (CF[m] << 6) | CF[r]] != WL[w] || (NL == 16 && WL[w] != 1)) { fprintf(stderr, "WL not symmetric\n"); return 2; }
    }
    int lg = argc > 5 ? atoi(argv[5]) : 28;
    CAP = 1ULL << lg; MASK = CAP - 1;
    KEYS = malloc(8 * CAP);
    if (!KEYS) { fprintf(stderr, "out of memory\n"); return 2; }
#pragma omp parallel for
    for (uint64_t i = 0; i < CAP; i++) KEYS[i] = EMPTY;
    uint64_t lim = CAP - CAP / 4, nv = 0;
    uint64_t *V = malloc(8 * lim);
    /* seeds: the first two letters */
    static uint8_t pair[64][64];
    for (int w = 0; w < (1 << 18); w++) if (WL[w]) pair[w >> 12][(w >> 6) & 63] = 1;
    for (int a = 0; a < 64; a++) for (int b = 0; b < 64; b++) if (pair[a][b]) {
        int32_t k = TAB[TOP[a]], kk = TAB[BOT[a]];
        if (k < 0 || kk < 0) continue;
        k = TAB[(size_t)k * NL + TOP[b]]; kk = TAB[(size_t)kk * NL + BOT[b]];      /* the first two letters: marks not read yet */
        if (k < 0 || kk < 0) continue;
        uint64_t c = canon(a, b, k, kk);
        if (insert(c)) V[nv++] = c;
    }
    uint64_t lo = 0; int level = 0;
    while (lo < nv) {
        uint64_t hi = nv;
#pragma omp parallel
        {
            uint64_t buf[4096]; int nb = 0;
#pragma omp for schedule(dynamic, 1024)
            for (uint64_t i = lo; i < hi; i++) {
                UNPACK(V[i]);
                const uint8_t *wl = WL + ((a_ << 12) | (b_ << 6));
                for (int c = 0; c < 64; c++) if (wl[c]) for (int m = 0; m < NM; m++) {
                    int32_t k2 = TAB[k_ * NL + LP(c, wl[c], m)], kk2 = TAB[kk_ * NL + LQ(c, wl[c], m)];
                    if (k2 < 0 || kk2 < 0) continue;
                    uint64_t t = canon(b_, c, k2, kk2);
                    if (insert(t)) {
                        buf[nb++] = t;
                        if (nb == 4096) {
                            uint64_t p = __atomic_fetch_add(&nv, nb, __ATOMIC_RELAXED);
                            if (p + nb > lim) { fprintf(stderr, "hash table full; raise LOG2CAP\n"); exit(2); }
                            memcpy(V + p, buf, 8 * (size_t)nb); nb = 0;
                        }
                    }
                }
            }
            if (nb) {
                uint64_t p = __atomic_fetch_add(&nv, nb, __ATOMIC_RELAXED);
                if (p + nb > lim) { fprintf(stderr, "hash table full; raise LOG2CAP\n"); exit(2); }
                memcpy(V + p, buf, 8 * (size_t)nb);
            }
        }
        lo = hi; level++;
    }
    fprintf(stderr, "%llu vertex orbits, %d levels (%.0fs)\n", (unsigned long long)nv, level, now() - t0);
    if (nv >= (1ULL << 31)) { fprintf(stderr, "too many vertices for int32\n"); return 2; }
    radix(V, nv);
    ID = malloc(4 * CAP);
#pragma omp parallel for schedule(static)
    for (uint64_t i = 0; i < nv; i++) { uint64_t h = hsh(V[i]) & MASK; while (KEYS[h] != V[i]) h = (h + 1) & MASK; ID[h] = (uint32_t)i; }
    uint64_t *off = malloc(8 * (nv + 1));
    off[0] = 0;
#pragma omp parallel for schedule(dynamic, 65536)
    for (uint64_t i = 0; i < nv; i++) {
        UNPACK(V[i]); int n = 0; const uint8_t *wl = WL + ((a_ << 12) | (b_ << 6));
        for (int c = 0; c < 64; c++) if (wl[c]) for (int m = 0; m < NM; m++) if (TAB[k_ * NL + LP(c, wl[c], m)] >= 0 && TAB[kk_ * NL + LQ(c, wl[c], m)] >= 0) n++;
        if (n > 255) { fprintf(stderr, "degree above 255\n"); exit(2); }
        off[i + 1] = n;
    }
    for (uint64_t i = 0; i < nv; i++) off[i + 1] += off[i];
    uint64_t ne = off[nv];
    fprintf(stderr, "%llu edge orbits (%.0fs)\n", (unsigned long long)ne, now() - t0);
    uint32_t *dst = malloc(4 * ne); uint8_t *cc = malloc(ne);
    if (!dst || !cc) { fprintf(stderr, "out of memory\n"); return 2; }
#pragma omp parallel for schedule(dynamic, 16384)
    for (uint64_t i = 0; i < nv; i++) {
        UNPACK(V[i]); uint64_t e = off[i]; const uint8_t *wl = WL + ((a_ << 12) | (b_ << 6));
        for (int c = 0; c < 64; c++) if (wl[c]) for (int m = 0; m < NM; m++) {
            int32_t k2 = TAB[k_ * NL + LP(c, wl[c], m)], kk2 = TAB[kk_ * NL + LQ(c, wl[c], m)];
            if (k2 < 0 || kk2 < 0) continue;
            cc[e] = (uint8_t)(c | (m << 6)); dst[e++] = find(canon(b_, c, k2, kk2));
        }
    }
    free(KEYS); free(ID);
    fprintf(stderr, "edges built (%.0fs)\n", now() - t0);
    /* trimming */
    uint8_t *al = malloc(nv), *in = malloc(nv); memset(al, 1, nv);
    uint64_t na = nv; int round = 0;
    for (;;) {
        memset(in, 0, nv);
#pragma omp parallel for schedule(dynamic, 65536)
        for (uint64_t i = 0; i < nv; i++) if (al[i]) {
            int o = 0;
            for (uint64_t e = off[i]; e < off[i + 1]; e++) if (__atomic_load_n(&al[dst[e]], __ATOMIC_RELAXED)) { o = 1; __atomic_store_n(&in[dst[e]], 1, __ATOMIC_RELAXED); }
            if (!o) __atomic_store_n(&al[i], 0, __ATOMIC_RELAXED);
        }
        uint64_t n2 = 0;
#pragma omp parallel for reduction(+:n2)
        for (uint64_t i = 0; i < nv; i++) { if (!in[i]) al[i] = 0; n2 += al[i]; }
        round++;
        if (n2 == na && round > 1) break;
        na = n2;
    }
    uint32_t *nw = (uint32_t *)malloc(4 * nv); uint64_t nn = 0, me = 0;
    for (uint64_t i = 0; i < nv; i++) { nw[i] = (uint32_t)nn; nn += al[i]; }
    uint8_t *deg = calloc(nn, 1);
    for (uint64_t i = 0; i < nv; i++) if (al[i]) {        /* in place: never ahead of the read position */
        uint64_t s = off[i], t = off[i + 1], m0 = me;
        for (uint64_t e = s; e < t; e++) if (al[dst[e]]) { cc[me] = cc[e]; dst[me++] = nw[dst[e]]; }
        deg[nw[i]] = (uint8_t)(me - m0); V[nw[i]] = V[i];
    }
    fprintf(stderr, "trimmed in %d rounds: %llu vertices, %llu edges (%.0fs)\n", round, (unsigned long long)nn, (unsigned long long)me, now() - t0);
    int64_t meta[2] = {(int64_t)nn, (int64_t)me};
    wr(argv[4], "meta", meta, 8, 2); wr(argv[4], "key", V, 8, nn); wr(argv[4], "deg", deg, 1, nn);
    wr(argv[4], "c", cc, 1, me); wr(argv[4], "dst", dst, 4, me);
    printf("vertices %llu edges %llu\n", (unsigned long long)nn, (unsigned long long)me);
    return 0;
}

/* Implicit product and streaming integer Bellman-Ford ([WS] E.1-E.2, 2026-12-13).

   The same product graph as csrc/product_build.c (window automaton on the last two column letters times
   the skeleton run on the top and on the bottom row pair), but no edge list is ever stored: the reachable
   vertices are kept in an open-addressing hash table of 64-bit keys (the vertex id is the slot index), and
   every sweep regenerates the edges of each vertex from the window bitmap and the transition table.
   Memory: 16 bytes per slot (key + potential) at load <= 1/2, plus a 4-byte BFS queue during the build,
   so about 32-40 bytes per vertex (against ~20 bytes per EDGE, E/V ~ 7, for the explicit arrays).

   Check: integer weights w(e) = D chi'(b) - phiD[kk][BOT c] + phiD[k][TOP c] on every step edge (start ->
   '1', '1' -> '2u', '2u'/'2c' -> '2c'; chi' = 0 off windows), with chi' = chi, or b chi + 1[window in X]
   when a bonus bitmap is given (the defect-cost form, as search/strip_bf_check.py).  Potentials start at 0
   on every vertex and are relaxed in place (h[t] = max(h[t], h[s] + w)) until a sweep changes nothing:
   that happens iff no cycle has positive weight, i.e. the certificate holds (eta = 0).  Relaxation runs
   with OpenMP threads and an atomic max; a fixed point is still a fixed point.

   input files: WL (262144 bytes, WL[l<<12 | m<<6 | r]); TAB (int32 K, then int32 K*16, -1 = reject;
   state 0 = start); PHI (int64 D, then int64 K*16 phiD); optional BX (262144 bytes, bonus windows) and
   bonus scale b.  Coupled certificates (2026-12-14): env IMPLICIT_WX = file of 2^18 int64 indexed like WL,
   the whole window term of the weight (D chi - D eta + sum_T [g_T(T w) - g_T(w)], all times D), replacing D chi'.
   Env IMPLICIT_DUMP = file (2026-12-15): on certification, every reachable vertex as (uint64 key, int64 h),
   unsorted, for search/strip_lean_export3.py STREAM=1 (h is the least fixed point >= 0, so it is invariant
   under any symmetry of the weighted graph).
   Env IMPLICIT_H0 = file of (uint64 key, int64 h) pairs (2026-12-26): the potentials start there instead of at 0; a vertex without a pair starts
   far below all of them.  Only a hint: the graph is built as always, and a fixed point is one from any start.  IMPLICIT_H0_SHIFT=n: the given potentials are moved up so that
   the least is n D, and the other vertices start at 0 (for the Lean export, which needs h >= 0 and h[start] = 0; without a gap of a few D the paths from the start lift every vertex).
   usage: implicit_bf WL TAB PHI MAX_SWEEPS [BX b]
   exit 0 = certified (fixed point), 1 = no fixed point within MAX_SWEEPS, 2 = error. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

static uint8_t WL[1 << 18], BX[1 << 18];
static int32_t K, *TAB;
static int64_t D, *PHI, BSCALE = 0, *WX = NULL;
static int TOP[64], BOT[64], CHI[64];

static int top_(int d) {
    int r = 0;
    for (int rr = -1; rr <= 0; rr++)
        for (int t = 0; t <= 1; t++)
            if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << ((rr + 1) + 2 * t);
    return r;
}
static int bot_(int d) {
    int r = 0;
    for (int rr = 0; rr <= 1; rr++)
        for (int t = 0; t <= 1; t++)
            if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << (rr + 2 * t);
    return r;
}
static int chi_(int d) {
    int a = (d >> 1) & 1, b = (d >> 4) & 1;
    return (a && b) ? 1 : (!a && !b) ? -1 : 0;
}

/* key = type(2) | a(6) | b(6) | k(25) | kk(25); type 0 start, 1 '1', 2 '2u', 3 '2c' */
#define EMPTY UINT64_MAX
static uint64_t *KEYS; static int64_t *H; static uint64_t CAP, MASK;
static uint32_t *Q; static uint64_t qn;

static inline uint64_t mkkey(int type, int a, int b, uint64_t k, uint64_t kk) {
    return ((uint64_t)type << 62) | ((uint64_t)a << 56) | ((uint64_t)b << 50) | (k << 25) | kk;
}
static inline uint64_t hsh(uint64_t key) { return (key * 0x9E3779B97F4A7C15ULL) >> 7; }
static inline int64_t find(uint64_t key) {
    uint64_t h = hsh(key) & MASK;
    while (KEYS[h] != EMPTY) { if (KEYS[h] == key) return (int64_t)h; h = (h + 1) & MASK; }
    return -1;
}
static uint64_t nv;
static void insert(uint64_t key) {
    uint64_t h = hsh(key) & MASK;
    while (KEYS[h] != EMPTY) { if (KEYS[h] == key) return; h = (h + 1) & MASK; }
    if (2 * (nv + 1) > CAP) { fprintf(stderr, "hash table full (capacity %llu); raise IMPLICIT_CAP\n", (unsigned long long)CAP); exit(2); }
    KEYS[h] = key; Q[qn++] = (uint32_t)h; nv++;
}

/* successors of slot s: calls f(t, w) for every step edge */
/* (2026-12-26) env IMPLICIT_TIME = file: the coupling in time on 3 x w blocks, for all periods: int64 w; int32 L[4][K]; int64 theta[8^w].  A block has the code of its columns in base 8,
   the oldest first, bit r of a column = row r - 1.  L[0][k], L[1][k]: the last w - 1 columns of x that the state k has read, as the rows -1, 0 (k on the top pair) and as the row 1 (k on the
   bottom pair) of such a code; L[2], L[3]: of F(x); columns before the start: 0 (or -1 for the whole code: no term). */
static int64_t TW, *THETA; static int32_t *LW[4];
static inline int64_t timew(int64_t k, int64_t kk, int c) {
    if (LW[0][k] < 0 || LW[1][kk] < 0) return 0;
    return THETA[(int64_t)(LW[0][k] | LW[1][kk]) << 3 | (c & 7)] - THETA[(int64_t)(LW[2][k] | LW[3][kk]) << 3 | (c >> 3)];
}
#define FOR_EDGES(s, BODY) do {                                                                    \
    uint64_t key_ = KEYS[s]; int type_ = (int)(key_ >> 62), a_ = (int)((key_ >> 56) & 63),         \
        b_ = (int)((key_ >> 50) & 63);                                                              \
    int64_t k_ = (int64_t)((key_ >> 25) & 0x1FFFFFF), kk_ = (int64_t)(key_ & 0x1FFFFFF);          \
    if (type_ == 0) {                                                                               \
        for (int d0 = 0; d0 < 64; d0++) {                                                           \
            if (!leftok[d0]) continue;                                                              \
            int32_t k2 = TAB[TOP[d0]], kk2 = TAB[BOT[d0]];                                          \
            if (k2 < 0 || kk2 < 0) continue;                                                        \
            uint64_t tkey = mkkey(1, d0, 0, (uint64_t)k2, (uint64_t)kk2);                           \
            int64_t w = -PHI[BOT[d0]] + PHI[TOP[d0]];                                               \
            BODY                                                                                    \
        }                                                                                           \
    } else if (type_ == 1) {                                                                        \
        for (int d1 = 0; d1 < 64; d1++) {                                                           \
            if (!pairok[a_][d1]) continue;                                                          \
            int32_t k2 = TAB[k_ * 16 + TOP[d1]], kk2 = TAB[kk_ * 16 + BOT[d1]];                     \
            if (k2 < 0 || kk2 < 0) continue;                                                        \
            uint64_t tkey = mkkey(2, a_, d1, (uint64_t)k2, (uint64_t)kk2);                          \
            int64_t w = -PHI[kk_ * 16 + BOT[d1]] + PHI[k_ * 16 + TOP[d1]];                          \
            BODY                                                                                    \
        }                                                                                           \
    } else {                                                                                        \
        int base_ = (a_ << 12) | (b_ << 6);                                                         \
        for (int c = 0; c < 64; c++) {                                                              \
            if (!WL[base_ | c]) continue;                                                           \
            int32_t k2 = TAB[k_ * 16 + TOP[c]], kk2 = TAB[kk_ * 16 + BOT[c]];                       \
            if (k2 < 0 || kk2 < 0) continue;                                                        \
            uint64_t tkey = mkkey(3, b_, c, (uint64_t)k2, (uint64_t)kk2);                           \
            int64_t chi = BSCALE ? BSCALE * CHI[b_] + BX[base_ | c] : CHI[b_];                      \
            int64_t w = (WX ? WX[base_ | c] : chi * D) - PHI[kk_ * 16 + BOT[c]] + PHI[k_ * 16 + TOP[c]] + (TW ? timew(k_, kk_, c) : 0); \
            BODY                                                                                    \
        }                                                                                           \
    }                                                                                               \
} while (0)

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: implicit_bf WL TAB PHI MAX_SWEEPS [BX b]\n"); return 2; }
    double t0 = now();
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(WL, 1, sizeof WL, f) != sizeof WL) { fprintf(stderr, "bad WL\n"); return 2; }
    fclose(f);
    f = fopen(argv[2], "rb");
    if (!f || fread(&K, 4, 1, f) != 1) { fprintf(stderr, "bad TAB\n"); return 2; }
    if (K >= (1 << 25)) { fprintf(stderr, "K too large for the 25-bit key\n"); return 2; }
    TAB = malloc(4 * (size_t)K * 16);
    if (fread(TAB, 4, (size_t)K * 16, f) != (size_t)K * 16) { fprintf(stderr, "short TAB\n"); return 2; }
    fclose(f);
    f = fopen(argv[3], "rb");
    if (!f || fread(&D, 8, 1, f) != 1) { fprintf(stderr, "bad PHI\n"); return 2; }
    PHI = malloc(8 * (size_t)K * 16);
    if (fread(PHI, 8, (size_t)K * 16, f) != (size_t)K * 16) { fprintf(stderr, "short PHI\n"); return 2; }
    fclose(f);
    long maxsw = atol(argv[4]);
    if (argc >= 7) {
        f = fopen(argv[5], "rb");
        if (!f || fread(BX, 1, sizeof BX, f) != sizeof BX) { fprintf(stderr, "bad BX\n"); return 2; }
        fclose(f);
        BSCALE = atol(argv[6]);
    }
    if (getenv("IMPLICIT_WX")) {   /* (2026-12-14) per-window integer weights (coupled certificates) */
        f = fopen(getenv("IMPLICIT_WX"), "rb");
        WX = malloc(8 * (size_t)(1 << 18));
        if (!f || !WX || fread(WX, 8, 1 << 18, f) != (1 << 18)) { fprintf(stderr, "bad WX\n"); return 2; }
        fclose(f);
        if (BSCALE) { fprintf(stderr, "WX and a bonus bitmap exclude each other\n"); return 2; }
        fprintf(stderr, "per-window weights from %s\n", getenv("IMPLICIT_WX"));
    }
    if (getenv("IMPLICIT_TIME")) {
        f = fopen(getenv("IMPLICIT_TIME"), "rb");
        if (!f || fread(&TW, 8, 1, f) != 1 || TW < 4 || TW > 8) { fprintf(stderr, "bad IMPLICIT_TIME\n"); return 2; }
        const size_t n = (size_t)1 << (3 * TW);
        for (int i = 0; i < 4; i++) { LW[i] = malloc(4 * (size_t)K); if (fread(LW[i], 4, K, f) != (size_t)K) { fprintf(stderr, "short IMPLICIT_TIME\n"); return 2; } }
        THETA = malloc(8 * n);
        if (fread(THETA, 8, n, f) != n || fgetc(f) != EOF) { fprintf(stderr, "bad size of IMPLICIT_TIME\n"); return 2; }
        fclose(f);
        for (int i = 0; i < 4; i++) for (int64_t k = 0; k < K; k++) if (LW[i][k] < -1 || LW[i][k] >= (int32_t)(n / 8)) { fprintf(stderr, "bad history\n"); return 2; }
        fprintf(stderr, "coupling in time on 3 x %lld blocks\n", (long long)TW);
    }
    for (int d = 0; d < 64; d++) { TOP[d] = top_(d); BOT[d] = bot_(d); CHI[d] = chi_(d); }
    uint8_t leftok[64] = {0}, pairok[64][64];
    memset(pairok, 0, sizeof pairok);
    for (int c = 0; c < (1 << 18); c++) if (WL[c]) { leftok[c >> 12] = 1; pairok[c >> 12][(c >> 6) & 63] = 1; }

    /* the hash table: IMPLICIT_CAP slots (a power of two), default from K (V/K ~ 60 at depth 4) */
    CAP = getenv("IMPLICIT_CAP") ? strtoull(getenv("IMPLICIT_CAP"), NULL, 10) : 0;
    if (!CAP) { CAP = 1 << 20; while (CAP < (uint64_t)K * 256) CAP <<= 1; }
    { uint64_t c = 1; while (c < CAP) c <<= 1; CAP = c; }
    if (CAP > (1ULL << 32)) { fprintf(stderr, "capacity above 2^32 slots needs 64-bit queue entries\n"); return 2; }
    MASK = CAP - 1;
    KEYS = malloc(8 * CAP); Q = malloc(4 * (CAP / 2 + 1));
    if (!KEYS || !Q) { fprintf(stderr, "out of memory for %llu slots\n", (unsigned long long)CAP); return 2; }
    memset(KEYS, 0xff, 8 * CAP);
    fprintf(stderr, "K %d, D %lld, bonus scale %lld; table %llu slots (%.1f GB)\n", K, (long long)D,
            (long long)BSCALE, (unsigned long long)CAP, 12.0 * CAP / 1e9);

    /* E.1: the reachable vertices, by BFS over regenerated edges */
    insert(mkkey(0, 0, 0, 0, 0));
    uint64_t qh = 0, ne = 0;
    while (qh < qn) {
        uint64_t s = Q[qh++];
        FOR_EDGES(s, { insert(tkey); ne++; });
        if ((qh & ((1u << 24) - 1)) == 0)
            fprintf(stderr, "  expanded %llu of %llu vertices (%.0fs)\n", (unsigned long long)qh, (unsigned long long)qn, now() - t0);
    }
    free(Q);
    fprintf(stderr, "reachable: %llu vertices, %llu step edges (%.0fs)\n", (unsigned long long)nv, (unsigned long long)ne, now() - t0);
    printf("vertices %llu step_edges %llu\n", (unsigned long long)nv, (unsigned long long)ne);
    fflush(stdout);

    /* E.2: in-place Bellman-Ford from h = 0 */
    H = calloc(CAP, 8);
    if (!H) { fprintf(stderr, "out of memory for potentials\n"); return 2; }
    if (getenv("IMPLICIT_H0")) {
        f = fopen(getenv("IMPLICIT_H0"), "rb");
        if (!f) { fprintf(stderr, "bad H0\n"); return 2; }
        static uint64_t buf[1 << 17];
        const int64_t none = INT64_MIN; int64_t mn = 0; uint64_t got = 0, all = 0, n;
        for (uint64_t s = 0; s < CAP; s++) H[s] = none;
        while ((n = fread(buf, 16, 1 << 16, f)) > 0) {
            all += n;
#pragma omp parallel for schedule(static) reduction(+:got) reduction(min:mn)
            for (uint64_t i = 0; i < n; i++) {
                int64_t t = find(buf[2 * i]), v = (int64_t)buf[2 * i + 1];
                if (v < -(1LL << 60) || v > (1LL << 60)) { fprintf(stderr, "H0 out of range\n"); exit(2); }
                if (t >= 0) { __atomic_store_n(&H[t], v, __ATOMIC_RELAXED); got++; if (v < mn) mn = v; }
            }
        }
        fclose(f);
        int64_t up = 0, rest = mn - 64 * D;
        if (getenv("IMPLICIT_H0_SHIFT")) {
            int64_t least = INT64_MAX;
            for (uint64_t s = 0; s < CAP; s++) if (H[s] != none && H[s] < least) least = H[s];
            up = least == INT64_MAX ? 0 : atoll(getenv("IMPLICIT_H0_SHIFT")) * D - least; rest = 0;
        }
        for (uint64_t s = 0; s < CAP; s++) H[s] = H[s] == none ? rest : H[s] + up;
        fprintf(stderr, "start from %llu of %llu given potentials%s, the others at %lld (%.0fs)\n", (unsigned long long)got, (unsigned long long)all, up ? " moved up" : "", (long long)rest, now() - t0);
    }
    for (long sw = 1; sw <= maxsw; sw++) {
        uint64_t changed = 0;
        int64_t hmax = INT64_MIN;
#pragma omp parallel for schedule(dynamic, 65536) reduction(+:changed) reduction(max:hmax)
        for (uint64_t s = 0; s < CAP; s++) {
            if (KEYS[s] == EMPTY) continue;
            int64_t hs = __atomic_load_n(&H[s], __ATOMIC_RELAXED);
            FOR_EDGES(s, {
                int64_t t = find(tkey);
                if (t < 0) { fprintf(stderr, "missing successor\n"); exit(2); }
                int64_t cand = hs + w;
                int64_t cur = __atomic_load_n(&H[t], __ATOMIC_RELAXED);
                while (cand > cur) {
                    if (__atomic_compare_exchange_n(&H[t], &cur, cand, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
                        changed++;
                        if (cand > hmax) hmax = cand;
                        break;
                    }
                }
            });
        }
        if (changed == 0) {
            int64_t mx = INT64_MIN, mn = INT64_MAX;
            for (uint64_t s = 0; s < CAP; s++) if (KEYS[s] != EMPTY) { if (H[s] > mx) mx = H[s]; if (H[s] < mn) mn = H[s]; }
            fprintf(stderr, "fixed point after %ld sweeps: every step edge holds, max cycle mean <= 0: CERTIFIED "
                    "(h in [%lld, %lld]) (%.0fs)\n", sw, (long long)mn, (long long)mx, now() - t0);
            if (getenv("IMPLICIT_DUMP")) {   /* (2026-12-15) the fixed point, for the streaming Lean exporter */
                FILE *g = fopen(getenv("IMPLICIT_DUMP"), "wb");
                if (!g) { fprintf(stderr, "cannot write %s\n", getenv("IMPLICIT_DUMP")); return 2; }
                uint64_t nd = 0;
                for (uint64_t s = 0; s < CAP; s++)
                    if (KEYS[s] != EMPTY) {
                        if (fwrite(&KEYS[s], 8, 1, g) != 1 || fwrite(&H[s], 8, 1, g) != 1) {
                            fprintf(stderr, "short write to %s\n", getenv("IMPLICIT_DUMP")); return 2;
                        }
                        nd++;
                    }
                fclose(g);
                fprintf(stderr, "dumped %llu (key, h) pairs to %s\n", (unsigned long long)nd, getenv("IMPLICIT_DUMP"));
            }
            printf("CERTIFIED sweeps %ld\n", sw);
            return 0;
        }
        if (sw % 25 == 0 || sw <= 3)
            fprintf(stderr, "  sweep %ld: %llu relaxations, max h %lld (%.0fs)\n", sw, (unsigned long long)changed,
                    (long long)hmax, now() - t0);
    }
    fprintf(stderr, "no fixed point within %ld sweeps: NOT certified\n", maxsw);
    printf("NOT_CERTIFIED\n");
    return 1;
}

/* Independent check of a certificate for strips with a third generation (2026-12-27, ROADMAP P.5): the step graph is made here from the table and the windows, not read.

   Unlike csrc/marked_orbits.c: a vertex is the pair (state of the top row pair, state of the bottom one), since a state knows the last three letters of its pair; nothing is folded by the
   flip; cells are handled one by one.  Every vertex that a strip can reach from the start is visited.  Steps that no oscillator can make go: a block (x, y, z) of which
   one of the eight images is on no infinite path occurs in no oscillator, since every image of an oscillator is read by strips; again and again until nothing changes.  On the steps left, integer potentials with H[target] >= H[source] + weight are
   sought by relaxation: they exist iff no cycle has positive weight.

   A letter of a row pair: x outer, x inner, y outer, y inner cell of the new column (bits 0-3), marks (z != x) of the outer and the inner cell of the column before (bits 4, 5).
   A block (x, y, z on 3 x 3 cells): bit r + 3 i for row r of column i; x | y << 9 | z << 18.

   input NAME.tab (int32 K, 64 K entries), NAME.sil (uint8 K: 1 = reads only letters without marks, or none; the entries 48, 51, 60 are steps that read nothing), NAME.inf (int32 K: the last three letters,
   the newest lowest, 6 bits each), NAME.win (uint8 2^18 by x | y << 9), NAME.wt (int64 2^27: weight of a block), NAME.phi (int64 64 K), all made by search/marked_check.py.
   optional NAME.psi (int64 2^21, by x on four columns a', a, b, c, 12 bits, | y on a', a, b << 12) and NAME.mir (int64 2^24, by x | y << 12 on the four columns): a step that reads the column c after
   a', a, b has the weight + psi(x on a'..c, y on a'..b) - psi(y on a'..c, z on a'..b) + mir(x, y on a'..c).  psi cancels over the generations, mir over a strip and its mirror image.
   optional H0 (int64 pairs key, value; key = state << 25 | state): a start for the potentials, only a hint.
   FOLD=1 in the environment (2026-12-31): a strip and the same strip upside down are one vertex.  Both pairs are read with the outer row first, so upside down the two states change places: the steps of (q, k)
   are those of (k, q) with every block upside down, and with the same weights if these are invariant, which search/marked_check.py tests on every number before it asks for this.  So potentials
   on the vertices (k <= q) with every step of theirs give potentials on all.  Half the vertices, steps and memory.
   usage: marked_check NAME LOG2CAP MAXSWEEPS [H0]      exit 0 = holds, 1 = not shown, 2 = error */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <omp.h>
#define EMPTY UINT64_MAX
static int32_t K, *TAB, *INF; static uint8_t *SIL, *WIN; static int64_t *WT, *PHI, *H, *PSI, *MIR;
static uint64_t *KEY, CAP, MASK;
static int FOLD;
static inline uint64_t one(uint64_t key) { const uint64_t k = key >> 25, q = key & 0x1FFFFFF; return FOLD && k > q ? q << 25 | k : key; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static void *rd(const char *pre, const char *ext, size_t want, size_t *len) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s%s", pre, ext); FILE *f = fopen(nm, "rb"); if (!f) { fprintf(stderr, "cannot read %s\n", nm); exit(2); }
    fseek(f, 0, SEEK_END); const size_t n = ftell(f); rewind(f); if (want && n != want) { fprintf(stderr, "%s: %zu bytes, not %zu\n", nm, n, want); exit(2); }
    char *p = malloc(n + 8); if (!p || fread(p, 1, n, f) != n) { fprintf(stderr, "short %s\n", nm); exit(2); } fclose(f); if (len) *len = n; return p;
}
static inline uint64_t slot(uint64_t key) { key ^= key >> 31; key *= 0xBF58476D1CE4E5B9ULL; key ^= key >> 29; return key & MASK; }
static inline int64_t find(uint64_t key) { uint64_t s = slot(key); for (;;) { const uint64_t x = __atomic_load_n(&KEY[s], __ATOMIC_RELAXED); if (x == key) return (int64_t)s; if (x == EMPTY) return -1; s = (s + 1) & MASK; } }
static inline int64_t insert(uint64_t key, int *fresh) {
    uint64_t s = slot(key); *fresh = 0;
    for (;;) {
        uint64_t x = __atomic_load_n(&KEY[s], __ATOMIC_RELAXED);
        if (x == EMPTY && __atomic_compare_exchange_n(&KEY[s], &x, key, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) { *fresh = 1; return (int64_t)s; }
        if (x == key) return (int64_t)s;
        s = (s + 1) & MASK;
    }
}
/* the steps of a vertex: calls the body with the target `to`, the weight `w` and the block `bl` (-1: nothing is read) */
#define EACH(key, ...) do { \
    const int32_t k_ = (int32_t)((key) >> 25), q_ = (int32_t)((key) & 0x1FFFFFF); const int sk = SIL[k_], sq = SIL[q_]; \
    static const int QUIET[3] = {48, 51, 60}; \
    if (sk) for (int j_ = 0; j_ < 3; j_++) { const int32_t t_ = TAB[64 * (size_t)k_ + QUIET[j_]]; if (t_ >= 0) { const uint64_t to = one((uint64_t)t_ << 25 | (uint32_t)q_); const int64_t w = PHI[64 * (size_t)k_ + QUIET[j_]]; const int64_t bl = -1; (void)w; (void)bl; __VA_ARGS__ } } \
    if (sq) for (int j_ = 0; j_ < 3; j_++) { const int32_t t_ = TAB[64 * (size_t)q_ + QUIET[j_]]; if (t_ >= 0) { const uint64_t to = one((uint64_t)k_ << 25 | (uint32_t)t_); const int64_t w = PHI[64 * (size_t)q_ + QUIET[j_]]; const int64_t bl = -1; (void)w; (void)bl; __VA_ARGS__ } } \
    /* x, y on the last three columns and the marks of the first two of them, from the letters of the two pairs: rows 0, 1 from the top pair (outer, inner), row 2 from the bottom pair (outer) */ \
    int x_ = 0, y_ = 0, d_ = 0; const int ik = INF[k_], iq = INF[q_]; \
    for (int i = 0; i < 3; i++) { const int e = (ik >> (6 * (2 - i))) & 63, f = (iq >> (6 * (2 - i))) & 63; \
        x_ |= ((e & 1) | (e >> 1 & 1) << 1 | (f & 1) << 2) << (3 * i); y_ |= ((e >> 2 & 1) | (e >> 3 & 1) << 1 | (f >> 2 & 1) << 2) << (3 * i); \
        if (i) d_ |= ((e >> 4 & 1) | (e >> 5 & 1) << 1 | (f >> 4 & 1) << 2) << (3 * (i - 1)); } \
    for (int m_ = 0; m_ < 8; m_++) {                          /* the marks of the newest column b */ \
        if ((sk && (m_ & 3)) || (sq && (m_ & 6))) continue; \
        const int z_ = x_ ^ (d_ | m_ << 6); if (!WIN[y_ | z_ << 9]) continue;       /* (y, z) must be a window of the set */ \
        const int64_t wb_ = WT[x_ | y_ << 9 | z_ << 18]; const int zb_ = z_ >> 7 & 1, yb_ = y_ >> 7 & 1; \
        for (int cx = 0; cx < 8; cx++) for (int cy = 0; cy < 8; cy++) {        /* the next column: x and y on it */ \
            const int x2 = (x_ >> 3) | cx << 6, y2 = (y_ >> 3) | cy << 6; if (!WIN[x2 | y2 << 9]) continue; \
            const int n_ = __builtin_popcount(y2 & ~16); if ((n_ == 3 || (yb_ && n_ == 2)) != zb_) continue;       /* z in the middle of b is what the rule says */ \
            const int et = (cx & 1) | (cx >> 1 & 1) << 1 | (cy & 1) << 2 | (cy >> 1 & 1) << 3 | (m_ & 1) << 4 | (m_ >> 1 & 1) << 5; \
            const int eb = (cx >> 2 & 1) | (cx >> 1 & 1) << 1 | (cy >> 2 & 1) << 2 | (cy >> 1 & 1) << 3 | (m_ >> 2 & 1) << 4 | (m_ >> 1 & 1) << 5; \
            const int32_t t_ = TAB[64 * (size_t)k_ + et], u_ = TAB[64 * (size_t)q_ + eb]; if (t_ < 0 || u_ < 0) continue; \
            const uint64_t to = one((uint64_t)t_ << 25 | (uint32_t)u_); const int64_t w = wb_ + PHI[64 * (size_t)k_ + et] + PHI[64 * (size_t)q_ + eb] + (PSI ? PSI[x_ | cx << 9 | y_ << 12] - PSI[y_ | cy << 9 | z_ << 12] + MIR[x_ | cx << 9 | (y_ | cy << 9) << 12] : 0); const int64_t bl = x_ | y_ << 9 | z_ << 18; (void)w; (void)bl; __VA_ARGS__ } } } while (0)

static FILE *LOST;                          /* LOST=file in the environment: the blocks that go, with the round (bits 27 up), for search/marked_lean_close.py */
static uint8_t *AL, *IN, *READ, *GOOD; static int P[8][512];
#define LIVE(to, bl) (AL[find(to)] && ((bl) < 0 || GOOD[bl]))
static uint32_t image(uint32_t b, int g) { return (uint32_t)P[g][b & 511] | (uint32_t)P[g][b >> 9 & 511] << 9 | (uint32_t)P[g][b >> 18] << 18; }
static void turns(void) {
    for (int q = 0; q < 512; q++) for (int g = 0; g < 8; g++) { P[g][q] = 0; for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) if (q >> (r + 3 * c) & 1) { int i = r, j = c; for (int n = 0; n < (g & 3); n++) { const int u = i; i = j; j = 2 - u; } if (g & 4) j = 2 - j; P[g][q] |= 1 << (i + 3 * j); } }
}
/* with FOLD the strips upside down read their blocks too: every block upside down (row r becomes 2 - r) */
static inline uint32_t over(uint32_t b) { const uint32_t t = 0111111111; return (b & t) << 2 | (b & t << 1) | (b >> 2 & t); }
static void upside(uint8_t *R) {
    if (!FOLD) return;
#pragma omp parallel for schedule(static)
    for (uint32_t b = 0; b < 1u << 27; b++) { const uint32_t c = over(b); if (c > b && (R[b] || R[c])) R[b] = R[c] = 1; }
}
/* AL: vertices on an infinite path of the steps left; GOOD: blocks of which all images are read on such paths.  Returns the number of steps left. */
static int64_t prune(const uint64_t *V, uint64_t nv, double t0) {
    turns();
    AL = calloc(CAP, 1); IN = malloc(CAP); READ = malloc(1 << 27); GOOD = malloc(1 << 27); if (!AL || !IN || !READ || !GOOD) exit(2);
    memset(GOOD, 1, 1 << 27); for (uint64_t i = 0; i < nv; i++) AL[find(V[i])] = 1;
    uint64_t na = nv;
    for (int round = 0;; round++) {
        for (;;) {
            memset(IN, 0, CAP); uint64_t n = 0;
#pragma omp parallel for schedule(dynamic, 4096)
            for (uint64_t i = 0; i < nv; i++) { const int64_t s = find(V[i]); if (!AL[s]) continue; int o = 0; EACH(V[i], { const int64_t g = find(to); if (AL[g] && (bl < 0 || GOOD[bl])) { o = 1; __atomic_store_n(&IN[g], 1, __ATOMIC_RELAXED); } }); if (!o) __atomic_store_n(&AL[s], 0, __ATOMIC_RELAXED); }
#pragma omp parallel for reduction(+:n)
            for (uint64_t s = 0; s < CAP; s++) { if (!IN[s]) AL[s] = 0; n += AL[s]; }
            if (n == na) break;
            na = n;
        }
        memset(READ, 0, 1 << 27); int64_t left = 0, lost = 0, have = 0;
#pragma omp parallel for schedule(dynamic, 4096) reduction(+:left)
        for (uint64_t i = 0; i < nv; i++) if (AL[find(V[i])]) EACH(V[i], { if (LIVE(to, bl)) { left++; if (bl >= 0) READ[bl] = 1; } });
        upside(READ);
#pragma omp parallel for schedule(dynamic, 65536) reduction(+:lost, have)
        for (uint32_t b = 0; b < 1u << 27; b++) if (READ[b]) { int ok = 1; for (int g = 1; g < 8 && ok; g++) ok = READ[image(b, g)]; if (ok) have++; else { lost++; GOOD[b] = 0; } }
        if (LOST) { uint32_t b = 0; for (; b < 1u << 27; b++) if (READ[b] && !GOOD[b]) { const uint32_t x = b | (uint32_t)round << 27; fwrite(&x, 4, 1, LOST); } fflush(LOST); }
        fprintf(stderr, "  round %d: %llu vertices, %lld steps on infinite paths; %lld blocks with all images, %lld without go (%.0fs)\n", round, (unsigned long long)na, (long long)left, (long long)have, (long long)lost, now() - t0);
        if (!lost) return left;
    }
}

/* STORE=1 in the environment: every step is looked up once and kept, and the hash table goes; what is computed is the same, pass by pass of the outer rounds (2026-12-28: 3.06e9 steps took 25 minutes
   for the first round through the hash table).  Kept are the target (4 bytes) and a bit: the block of the step can still occur.  The block itself is made again from the table where it is needed
   (2026-12-29; before, 4 more bytes a step: 60 GB for 6.0e9 steps) */
static int stored(int argc, char **argv, const uint64_t *V, const uint64_t nv, const int64_t ne, double t0) {
    if (nv >= UINT32_MAX) return 2;
    uint32_t *id = malloc(4 * CAP), *to_; uint64_t *can; uint64_t *off = malloc(8 * (nv + 1)); H = calloc(nv, 8); if (!id || !off || !H) return 2;
#pragma omp parallel for schedule(static)
    for (uint64_t i = 0; i < nv; i++) id[find(V[i])] = (uint32_t)i;
    off[0] = 0;
#pragma omp parallel for schedule(dynamic, 4096)
    for (uint64_t i = 0; i < nv; i++) { uint64_t n = 0; EACH(V[i], { n++; }); off[i + 1] = n; }
    for (uint64_t i = 0; i < nv; i++) off[i + 1] += off[i];
    if (off[nv] != (uint64_t)ne) { fprintf(stderr, "%llu steps, not %lld\n", (unsigned long long)off[nv], (long long)ne); return 2; }
    to_ = malloc(4 * (size_t)ne + 4); can = malloc((size_t)ne / 64 * 8 + 8); if (!to_ || !can) return 2; memset(can, 0xFF, (size_t)ne / 64 * 8 + 8);
#pragma omp parallel for schedule(dynamic, 4096)
    for (uint64_t i = 0; i < nv; i++) { uint64_t e = off[i]; EACH(V[i], { to_[e++] = id[find(to)]; }); }
    if (argc > 4) { size_t len; uint64_t *h = rd(argv[4], "", 0, &len); uint64_t hit = 0; for (size_t i = 0; i < len / 16; i++) { const int64_t s = find(one(h[2 * i])); if (s >= 0) { H[id[s]] = (int64_t)h[2 * i + 1]; hit++; } } fprintf(stderr, "start given for %llu vertices\n", (unsigned long long)hit); free(h); }
    free(id); free(KEY); fprintf(stderr, "  steps kept (%.0fs)\n", now() - t0);
    turns(); AL = malloc(nv); IN = malloc(nv); READ = malloc(1 << 27); GOOD = malloc(1 << 27); if (!AL || !IN || !READ || !GOOD) return 2;
    memset(GOOD, 1, 1 << 27); memset(AL, 1, nv); uint64_t na = nv; int64_t left;
#define CAN(e) ((int)(can[(e) >> 6] >> ((e) & 63) & 1))
#define LEFT(e) (AL[to_[e]] && CAN(e))
    for (int round = 0;; round++) {
        for (;;) {
            memset(IN, 0, nv); uint64_t n = 0;
#pragma omp parallel for schedule(dynamic, 16384)
            for (uint64_t i = 0; i < nv; i++) { if (!__atomic_load_n(&AL[i], __ATOMIC_RELAXED)) continue; int o = 0; for (uint64_t e = off[i]; e < off[i + 1]; e++) if (LEFT(e)) { o = 1; if (!IN[to_[e]]) __atomic_store_n(&IN[to_[e]], 1, __ATOMIC_RELAXED); } if (!o) __atomic_store_n(&AL[i], 0, __ATOMIC_RELAXED); }
#pragma omp parallel for reduction(+:n)
            for (uint64_t i = 0; i < nv; i++) { if (!IN[i]) AL[i] = 0; n += AL[i]; }
            if (n == na) break;
            na = n;
        }
        memset(READ, 0, 1 << 27); int64_t lost = 0, have = 0; left = 0;
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:left)
        for (uint64_t i = 0; i < nv; i++) if (AL[i]) { uint64_t e = off[i]; EACH(V[i], { const uint64_t f = e++; if (!LEFT(f)) continue; left++; if (bl >= 0 && !READ[bl]) __atomic_store_n(&READ[bl], 1, __ATOMIC_RELAXED); }); }
        upside(READ);
#pragma omp parallel for schedule(dynamic, 65536) reduction(+:lost, have)
        for (uint32_t b = 0; b < 1u << 27; b++) if (READ[b]) { int ok = 1; for (int g = 1; g < 8 && ok; g++) ok = READ[image(b, g)]; if (ok) have++; else { lost++; GOOD[b] = 0; } }
        if (LOST) { uint32_t b = 0; for (; b < 1u << 27; b++) if (READ[b] && !GOOD[b]) { const uint32_t x = b | (uint32_t)round << 27; fwrite(&x, 4, 1, LOST); } fflush(LOST); }
        fprintf(stderr, "  round %d: %llu vertices, %lld steps on infinite paths; %lld blocks with all images, %lld without go (%.0fs)\n", round, (unsigned long long)na, (long long)left, (long long)have, (long long)lost, now() - t0);
        if (!lost) break;
#pragma omp parallel for schedule(dynamic, 16384)
        for (uint64_t i = 0; i < nv; i++) if (AL[i]) { uint64_t e = off[i]; EACH(V[i], { const uint64_t f = e++; if (bl >= 0 && !GOOD[bl]) __atomic_fetch_and(&can[f >> 6], ~(1ULL << (f & 63)), __ATOMIC_RELAXED); }); }
    }
    if (LOST) { fclose(LOST); if (atol(argv[3]) == 0) return 3; }
    uint8_t *nxt = calloc(nv, 1); if (!nxt) return 2;
    for (long sw = 1; sw <= atol(argv[3]); sw++) {
        int64_t up = 0, act = 0;
#pragma omp parallel for schedule(dynamic, 4096) reduction(+:up, act)
        for (uint64_t i = 0; i < nv; i++) {
            if (!AL[i] || (sw > 1 && !__atomic_exchange_n(&nxt[i], 0, __ATOMIC_ACQ_REL))) continue;
            act++; const int64_t h = __atomic_load_n(&H[i], __ATOMIC_ACQUIRE); uint64_t e = off[i];
            EACH(V[i], { const uint64_t f = e++; if (!LEFT(f)) continue; const int64_t v = h + w; const uint32_t g = to_[f]; int64_t cur = __atomic_load_n(&H[g], __ATOMIC_RELAXED);
                while (v > cur) if (__atomic_compare_exchange_n(&H[g], &cur, v, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) { up++; __atomic_store_n(&nxt[g], 1, __ATOMIC_RELEASE); break; } });
        }
        if (sw <= 3 || sw % 50 == 0) fprintf(stderr, "  sweep %ld: %lld active, %lld raised (%.0fs)\n", sw, (long long)act, (long long)up, now() - t0);
        if (up) continue;
        int64_t bad = 0, seen = 0;                                  /* the statement itself, once more over every step, made again from the table: its target and its bit are those that were kept */
#pragma omp parallel for schedule(dynamic, 4096) reduction(+:bad, seen)
        for (uint64_t i = 0; i < nv; i++) if (AL[i]) { const int64_t h = H[i]; uint64_t e = off[i]; EACH(V[i], { const uint64_t f = e++; bad += V[to_[f]] != to || CAN(f) != (bl < 0 || GOOD[bl]); if (!LEFT(f)) continue; seen++; bad += h + w > H[to_[f]]; }); }
        if (bad || seen != left) { fprintf(stderr, "%lld steps fail at the end\n", (long long)bad); return 1; }
        printf("HOLDS: %llu vertices, %lld steps, %ld sweeps (%.0fs)\n", (unsigned long long)na, (long long)left, sw, now() - t0);
        return 0;
    }
    printf("NOT SHOWN within %s sweeps (%.0fs)\n", argv[3], now() - t0);
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: marked_check NAME LOG2CAP MAXSWEEPS [H0]\n"); return 2; }
    FOLD = getenv("FOLD") && atoi(getenv("FOLD")); const double t0 = now(); int32_t *t = rd(argv[1], ".tab", 0, NULL); K = t[0]; TAB = t + 1; if (K >= 1 << 25) return 2;
    SIL = rd(argv[1], ".sil", K, NULL); INF = rd(argv[1], ".inf", 4 * (size_t)K, NULL); WIN = rd(argv[1], ".win", 1 << 18, NULL); WT = rd(argv[1], ".wt", (size_t)8 << 27, NULL); PHI = rd(argv[1], ".phi", 512 * (size_t)K, NULL);
    { char nm[4096]; snprintf(nm, sizeof nm, "%s.psi", argv[1]); FILE *f = fopen(nm, "rb"); if (f) { fclose(f); PSI = rd(argv[1], ".psi", (size_t)8 << 21, NULL); MIR = rd(argv[1], ".mir", (size_t)8 << 24, NULL); } }
    CAP = 1ULL << atoi(argv[2]); MASK = CAP - 1; KEY = malloc(8 * CAP); const uint64_t lim = CAP / 10 * 7; uint64_t *V = malloc(8 * lim), nv = 0; if (!KEY || !V) return 2;
#pragma omp parallel for
    for (uint64_t i = 0; i < CAP; i++) KEY[i] = EMPTY;
    /* the start: three columns read from state 0, any marks on the first two (the first letter: no marks) */
    for (int w = 0; w < 1 << 18; w++) if (WIN[w]) for (int d = 0; d < 64; d++) {
        const int x = w & 511, y = w >> 9; int32_t k = 0, q = 0;
        for (int i = 0; i < 3 && k >= 0 && q >= 0; i++) {
            const int cx = x >> (3 * i) & 7, cy = y >> (3 * i) & 7, m = i ? d >> (3 * (i - 1)) & 7 : 0;
            k = TAB[64 * (size_t)k + ((cx & 1) | (cx >> 1 & 1) << 1 | (cy & 1) << 2 | (cy >> 1 & 1) << 3 | (m & 1) << 4 | (m >> 1 & 1) << 5)];
            q = TAB[64 * (size_t)q + ((cx >> 2 & 1) | (cx >> 1 & 1) << 1 | (cy >> 2 & 1) << 2 | (cy >> 1 & 1) << 3 | (m >> 2 & 1) << 4 | (m >> 1 & 1) << 5)];
        }
        if (k < 0 || q < 0) { fprintf(stderr, "the table rejects a start\n"); return 1; }
        int fr; const uint64_t key = one((uint64_t)k << 25 | (uint32_t)q); insert(key, &fr); if (fr) V[nv++] = key;
    }
    int64_t ne = 0; uint64_t lo = 0;
    while (lo < nv) {
        const uint64_t hi = nv; int full = 0;
#pragma omp parallel reduction(+:ne) reduction(|:full)
        {
            uint64_t buf[1024]; int nb = 0;
#pragma omp for schedule(dynamic, 512)
            for (uint64_t i = lo; i < hi; i++) { if (full) continue; EACH(V[i], { ne++; int fr; insert(to, &fr); if (fr) { buf[nb++] = to; if (nb == 1024) { const uint64_t p = __atomic_fetch_add(&nv, nb, __ATOMIC_RELAXED); if (p + nb > lim) { full = 1; nb = 0; break; } memcpy(V + p, buf, 8 * nb); nb = 0; } } }); }
            if (nb && !full) { const uint64_t p = __atomic_fetch_add(&nv, nb, __ATOMIC_RELAXED); if (p + nb > lim) full = 1; else memcpy(V + p, buf, 8 * nb); }
        }
        if (full) { fprintf(stderr, "hash table full; raise LOG2CAP\n"); return 2; }
        lo = hi;
    }
    fprintf(stderr, "%llu vertices, %lld steps (%.0fs)\n", (unsigned long long)nv, (long long)ne, now() - t0);
    if (getenv("LOST") && !(LOST = fopen(getenv("LOST"), "wb"))) return 2;
    if (getenv("STORE") && atoi(getenv("STORE"))) {              /* STORE_GB: not more memory than this; what does not fit goes through the hash table, slower and with the same result */
        const double gb = (12.0 * (double)CAP + 26.0 * (double)nv + 4.13 * (double)ne) / 1e9;
        if (!getenv("STORE_GB") || gb <= atof(getenv("STORE_GB"))) return stored(argc, argv, V, nv, ne, t0);
        fprintf(stderr, "the steps are not kept: that would take %.0f GB\n", gb);
    }
    ne = prune(V, nv, t0);
    if (LOST) { fclose(LOST); if (atol(argv[3]) == 0) return 3; }          /* no sweeps asked: nothing is shown */
    { uint64_t n = 0; for (uint64_t i = 0; i < nv; i++) if (AL[find(V[i])]) V[n++] = V[i]; nv = n; }
    H = calloc(CAP, 8); if (!H) return 2;
    if (argc > 4) { size_t len; uint64_t *h = rd(argv[4], "", 0, &len); uint64_t hit = 0; for (size_t i = 0; i < len / 16; i++) { const int64_t s = find(one(h[2 * i])); if (s >= 0) { H[s] = (int64_t)h[2 * i + 1]; hit++; } } fprintf(stderr, "start given for %llu vertices\n", (unsigned long long)hit); free(h); }
    uint8_t *act = malloc(nv), *nxt = calloc(CAP, 1); if (!act || !nxt) return 2; memset(act, 1, nv);
    for (long sw = 1; sw <= atol(argv[3]); sw++) {
        int64_t up = 0, na = 0;
#pragma omp parallel for schedule(dynamic, 4096) reduction(+:up, na)
        for (uint64_t i = 0; i < nv; i++) {
            const int64_t s = find(V[i]); if (sw > 1 && !__atomic_exchange_n(&nxt[s], 0, __ATOMIC_ACQ_REL)) continue;
            na++; const int64_t h = __atomic_load_n(&H[s], __ATOMIC_ACQUIRE);
            EACH(V[i], { if (!LIVE(to, bl)) continue; const int64_t v = h + w; const int64_t g = find(to); int64_t cur = __atomic_load_n(&H[g], __ATOMIC_RELAXED);
                while (v > cur) if (__atomic_compare_exchange_n(&H[g], &cur, v, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) { up++; __atomic_store_n(&nxt[g], 1, __ATOMIC_RELEASE); break; } });
        }
        if (sw <= 3 || sw % 50 == 0) fprintf(stderr, "  sweep %ld: %lld active, %lld raised (%.0fs)\n", sw, (long long)na, (long long)up, now() - t0);
        if (up) continue;
        int64_t bad = 0, seen = 0;                                  /* the statement itself, once more over every step */
#pragma omp parallel for schedule(dynamic, 4096) reduction(+:bad, seen)
        for (uint64_t i = 0; i < nv; i++) { const int64_t h = H[find(V[i])]; EACH(V[i], { if (!LIVE(to, bl)) continue; const int64_t g = find(to); seen++; bad += h + w > H[g]; }); }
        if (bad || seen != ne) { fprintf(stderr, "%lld steps fail at the end\n", (long long)bad); return 1; }
        printf("HOLDS: %llu vertices, %lld steps, %ld sweeps (%.0fs)\n", (unsigned long long)nv, (long long)ne, sw, now() - t0);
        return 0;
    }
    printf("NOT SHOWN within %s sweeps (%.0fs)\n", argv[3], now() - t0);
    return 1;
}

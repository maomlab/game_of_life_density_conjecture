/* The numbered vertices of a marked certificate for its Lean form (GolDensity/StripMarkedPack.lean; 2026-12-27, ROADMAP P.4).  Written by search/marked_lean_export.py's rules:
   a vertex is an unordered pair of states {a, b}, a <= b, a read as the upper row pair and b as the lower one, both with the outer row first; the vertices are all those that the first three
   columns reach under the steps that Lean's test asks for (MPack.fAllowed, rdT, rdB, fSil): nothing is left out, dead ends stay.
   Letters: c = x bits 0-2, y bits 3-5 of a column, m = the marks of the column before; x = c + 64 m.

   input  NAME.ltab (int32 K, 64 K entries, -1 = none), NAME.lkind (uint8 K; 0 any letter, 1 letters with a mark, 2 silent 51 and 60, 3 letters without a mark and silent 48, 4, 5 letters without a mark),
          NAME.linf (int32 K: the last three letters, the newest lowest), NAME.lwm (uint64 4096: window masks), NAME.lpay (int64 2^18 * 512: what is paid at the window 4096 a + 64 b + c with the marks
          m0 + 8 m1 + 64 m2, minus eta), NAME.lphi (int64 64 K); with ties on four columns (GolDensity/StripTiesFast.lean) also NAME.lgt (int64 2^18 * 64: paid at the window when the letter c is read)
          and NAME.lqt (int64 2^18 * 8: given back at the window one generation later, by the cells c >> 3)
   output NAME.vkey (uint64: a << 25 | b, sorted), NAME.vh (int64: potentials, h(target) + weight <= h), NAME.vdeg (uint16), NAME.vedge (uint64: x | target << 12, vertex by vertex), NAME.vsil (uint32, four
          a vertex), NAME.vfst (uint32 2^18 * 64: the vertex after three columns with the marks m0 + 8 m1)
   usage: marked_lean NAME LOG2CAP MAXSWEEPS      exit 0 = done, 1 = no potentials found */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <omp.h>
#define EMPTY UINT64_MAX
static int32_t K, *TAB, *INF; static uint8_t *KIND; static uint64_t *WM, NX[4096], RT[6][8], RB[6][8]; static int64_t *PAY, *PHI, *H, *GT, *QT;
static uint64_t *KEY, CAP, MASK; static uint32_t *ID; static int TOP[512], BOT[512];
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static void *rd(const char *pre, const char *ext, size_t want) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s%s", pre, ext); FILE *f = fopen(nm, "rb"); if (!f) { fprintf(stderr, "cannot read %s\n", nm); exit(2); }
    fseek(f, 0, SEEK_END); const size_t n = ftell(f); rewind(f); if (want && n != want) { fprintf(stderr, "%s: %zu bytes, not %zu\n", nm, n, want); exit(2); }
    char *p = malloc(n + 8); if (!p || fread(p, 1, n, f) != n) { fprintf(stderr, "short %s\n", nm); exit(2); } fclose(f); return p;
}
static void wr(const char *pre, const char *ext, const void *p, size_t n) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s%s", pre, ext); FILE *f = fopen(nm, "wb"); if (!f || fwrite(p, 1, n, f) != n || fclose(f)) { fprintf(stderr, "cannot write %s\n", nm); exit(2); }
}
static inline uint64_t slot(uint64_t key) { key ^= key >> 31; key *= 0xBF58476D1CE4E5B9ULL; key ^= key >> 29; return key & MASK; }
static inline uint64_t find(uint64_t key) { uint64_t s = slot(key); for (;;) { const uint64_t x = __atomic_load_n(&KEY[s], __ATOMIC_RELAXED); if (x == key) return s; if (x == EMPTY) { fprintf(stderr, "missing vertex\n"); exit(2); } s = (s + 1) & MASK; } }
static inline int insert(uint64_t key) {
    uint64_t s = slot(key);
    for (;;) {
        uint64_t x = __atomic_load_n(&KEY[s], __ATOMIC_RELAXED);
        if (x == EMPTY && __atomic_compare_exchange_n(&KEY[s], &x, key, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return 1;
        if (x == key) return 0;
        s = (s + 1) & MASK;
    }
}
static inline uint64_t pair(uint64_t a, uint64_t b) { return a <= b ? a << 25 | b : b << 25 | a; }
static inline int up(int c, int m) { return c >> 3 | ((c & 7) ^ m) << 3; }
static inline int jc(int e, int f) { return (e & 3) | (f & 1) << 2 | (e >> 2 & 3) << 3 | (f >> 2 & 1) << 5; }
static inline int jm(int e, int f) { return (e >> 4 & 3) | (f >> 4 & 1) << 2; }
/* the steps of the vertex a << 25 | b: calls the body with the target `to`, the weight `w` and the letter `x` (-1 - s: the silent step of place s) */
#define EACH(key, ...) do { \
    const int32_t a_ = (int32_t)((key) >> 25), b_ = (int32_t)((key) & 0x1FFFFFF); const int32_t *ta = TAB + 64 * (size_t)a_, *tb = TAB + 64 * (size_t)b_; \
    const int64_t *pa = PHI + 64 * (size_t)a_, *pb = PHI + 64 * (size_t)b_; const int ka = KIND[a_], kb = KIND[b_]; \
    for (int s_ = 0; s_ < 2; s_++) { \
        if (ka == 2 || (ka == 3 && s_ == 0)) { const int g_ = ka == 3 ? 48 : s_ ? 60 : 51; const uint64_t to = pair(ta[g_], b_); const int64_t w = pa[g_]; const int x = -1 - s_; (void)w; (void)x; __VA_ARGS__ } \
        if (kb == 2 || (kb == 3 && s_ == 0)) { const int g_ = kb == 3 ? 48 : s_ ? 60 : 51; const uint64_t to = pair(a_, tb[g_]); const int64_t w = pb[g_]; const int x = -3 - s_; (void)w; (void)x; __VA_ARGS__ } } \
    if (ka != 2 && kb != 2) { \
        const int l_ = INF[a_], r_ = INF[b_], c0 = jc(l_ >> 12 & 63, r_ >> 12 & 63), c1 = jc(l_ >> 6 & 63, r_ >> 6 & 63), c2 = jc(l_ & 63, r_ & 63), m0 = jm(l_ >> 6 & 63, r_ >> 6 & 63), m1 = jm(l_ & 63, r_ & 63); \
        const int64_t *py = PAY + 512 * (size_t)(c0 << 12 | c1 << 6 | c2) + (m0 | m1 << 3); const int z0 = up(c0, m0), z1 = up(c1, m1); const int64_t *gt_ = GT ? GT + 64 * (size_t)(c0 << 12 | c1 << 6 | c2) : NULL; \
        for (int m_ = 0; m_ < 8; m_++) { const int z2 = up(c2, m_); if (!(WM[z0 << 6 | z1] >> z2 & 1)) continue; \
            uint64_t L_ = WM[c1 << 6 | c2] & NX[z1 << 6 | z2] & RT[ka][m_] & RB[kb][m_]; \
            while (L_) { const int c_ = __builtin_ctzll(L_); L_ &= L_ - 1; const int x = c_ | m_ << 6; const int32_t t_ = ta[TOP[x]], u_ = tb[BOT[x]]; \
                if (t_ < 0 || u_ < 0) { fprintf(stderr, "the table rejects a letter\n"); exit(2); } \
                const uint64_t to = pair(t_, u_); const int64_t w = py[64 * m_] + pa[TOP[x]] + pb[BOT[x]] + (gt_ ? gt_[c_] - QT[8 * (size_t)(z0 << 12 | z1 << 6 | z2) + (c_ >> 3)] : 0); (void)w; __VA_ARGS__ } } } } while (0)
static int cmp(const void *a, const void *b) { const uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y; }
static int reads(int k, int g) { return k == 0 || (k == 1 ? g >= 16 : k == 2 ? 0 : g < 16); }

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: marked_lean NAME LOG2CAP MAXSWEEPS\n"); return 2; }
    const char *nm = argv[1]; const double t0 = now(); int32_t *t = rd(nm, ".ltab", 0); K = t[0]; TAB = t + 1; if (K >= 1 << 24) return 2;
    KIND = rd(nm, ".lkind", K); INF = rd(nm, ".linf", 4 * (size_t)K); WM = rd(nm, ".lwm", 8 * 4096); PAY = rd(nm, ".lpay", (size_t)8 << 27); PHI = rd(nm, ".lphi", 512 * (size_t)K);
    { char p[4096]; snprintf(p, sizeof p, "%s.lgt", nm); FILE *f = fopen(p, "rb"); if (f) { fclose(f); GT = rd(nm, ".lgt", (size_t)8 << 24); QT = rd(nm, ".lqt", (size_t)8 << 21); } }
    for (int x = 0; x < 512; x++) { const int c = x & 63, m = x >> 6; TOP[x] = (c & 3) | (c >> 3 & 3) << 2 | (m & 3) << 4; BOT[x] = (c >> 2 & 1) | (c >> 1 & 1) << 1 | (c >> 5 & 1) << 2 | (c >> 4 & 1) << 3 | (m >> 2 & 1) << 4 | (m >> 1 & 1) << 5; }
    for (int k = 0; k < 6; k++) for (int x = 0; x < 512; x++) { if (reads(k, TOP[x])) RT[k][x >> 6] |= 1ULL << (x & 63); if (reads(k, BOT[x])) RB[k][x >> 6] |= 1ULL << (x & 63); }
    for (int i = 0; i < 4096; i++) { unsigned o = 0; for (int z = 0; z < 8; z++) o |= WM[i] >> (8 * z) & 255; for (int b = 0; b < 8; b++) if (o >> b & 1) NX[i] |= 255ULL << (8 * b); }
    CAP = 1ULL << atoi(argv[2]); MASK = CAP - 1; KEY = malloc(8 * CAP); const uint64_t lim = CAP / 10 * 7; uint64_t *V = malloc(8 * lim), nv = 0; if (!KEY || !V) return 2;
#pragma omp parallel for
    for (uint64_t i = 0; i < CAP; i++) KEY[i] = EMPTY;
    uint64_t *FST = malloc(((size_t)8 << 18) * 64); if (!FST) return 2; memset(FST, 255, ((size_t)8 << 18) * 64);
    for (int w = 0; w < 1 << 18; w++) if (WM[w >> 6] >> (w & 63) & 1) for (int d = 0; d < 64; d++) {
        int32_t k = 0, q = 0; const int xs[3] = {w >> 12, (w >> 6 & 63) | (d & 7) << 6, (w & 63) | (d >> 3) << 6};
        for (int i = 0; i < 3; i++) { k = TAB[64 * (size_t)k + TOP[xs[i]]]; q = TAB[64 * (size_t)q + BOT[xs[i]]]; if (k < 0 || q < 0) { fprintf(stderr, "the table rejects a start\n"); return 2; } }
        const uint64_t key = pair(k, q); FST[64 * (size_t)w + d] = key; if (insert(key)) V[nv++] = key;
    }
    int64_t ne = 0; uint64_t lo = 0;
    while (lo < nv) {
        const uint64_t hi = nv; int full = 0;
#pragma omp parallel reduction(+:ne) reduction(|:full)
        {
            uint64_t buf[1024]; int nb = 0;
#pragma omp for schedule(dynamic, 512)
            for (uint64_t i = lo; i < hi; i++) { if (full) continue; EACH(V[i], { ne++; if (insert(to)) { buf[nb++] = to; if (nb == 1024) { const uint64_t p = __atomic_fetch_add(&nv, nb, __ATOMIC_RELAXED); if (p + nb > lim) full = 1; else memcpy(V + p, buf, 8 * nb); nb = 0; } } }); }
            if (nb && !full) { const uint64_t p = __atomic_fetch_add(&nv, nb, __ATOMIC_RELAXED); if (p + nb > lim) full = 1; else memcpy(V + p, buf, 8 * nb); }
        }
        if (full) { fprintf(stderr, "hash table full; raise LOG2CAP\n"); return 2; }
        lo = hi;
    }
    fprintf(stderr, "%llu vertices, %lld steps (%.0fs)\n", (unsigned long long)nv, (long long)ne, now() - t0);
    if (nv >= 1ULL << 28) { fprintf(stderr, "more than 2^28 vertices\n"); return 2; }
    if (argc > 4) return 0;
    qsort(V, nv, 8, cmp); ID = malloc(4 * CAP); H = calloc(nv, 8); uint8_t *act = malloc(nv), *nxt = calloc(nv, 1); if (!ID || !H || !act || !nxt) return 2;
#pragma omp parallel for
    for (uint64_t i = 0; i < nv; i++) ID[find(V[i])] = (uint32_t)i;
    memset(act, 1, nv); int done = 0;
    for (long sw = 1; sw <= atol(argv[3]) && !done; sw++) {          /* H = -h: H(target) >= H + w */
        int64_t raised = 0;
#pragma omp parallel for schedule(dynamic, 4096) reduction(+:raised)
        for (uint64_t i = 0; i < nv; i++) {
            if (!__atomic_exchange_n(&act[i], 0, __ATOMIC_ACQ_REL)) continue;
            const int64_t h = __atomic_load_n(&H[i], __ATOMIC_ACQUIRE);
            EACH(V[i], { const int64_t v = h + w; const uint32_t g = ID[find(to)]; int64_t cur = __atomic_load_n(&H[g], __ATOMIC_RELAXED);
                while (v > cur) if (__atomic_compare_exchange_n(&H[g], &cur, v, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) { raised++; __atomic_store_n(&act[g], 1, __ATOMIC_RELEASE); break; } });
        }
        if (sw <= 3 || sw % 50 == 0) fprintf(stderr, "  sweep %ld: %lld raised (%.0fs)\n", sw, (long long)raised, now() - t0);
        if (!raised) { done = 1; fprintf(stderr, "potentials after %ld sweeps (%.0fs)\n", sw, now() - t0); }
    }
    if (!done) { fprintf(stderr, "no potentials\n"); return 1; }
    uint16_t *deg = calloc(nv, 2); uint32_t *sil = calloc(4 * nv, 4); uint64_t *off = malloc(8 * (nv + 1)); int64_t bad = 0; if (!deg || !sil || !off) return 2;
#pragma omp parallel for schedule(dynamic, 4096)
    for (uint64_t i = 0; i < nv; i++) { int n = 0; EACH(V[i], { (void)to; n += x >= 0; }); deg[i] = n; }
    off[0] = 0; for (uint64_t i = 0; i < nv; i++) off[i + 1] = off[i] + deg[i];
    uint64_t *E = malloc(8 * off[nv] + 8); if (!E) return 2;
#pragma omp parallel for schedule(dynamic, 4096) reduction(+:bad)
    for (uint64_t i = 0; i < nv; i++) { uint64_t p = off[i]; EACH(V[i], { const uint64_t g = ID[find(to)]; bad += H[i] + w > H[g]; if (x >= 0) E[p++] = (uint64_t)x | g << 12; else sil[4 * i + (-1 - x)] = (uint32_t)g; }); }
    if (bad) { fprintf(stderr, "%lld steps fail\n", (long long)bad); return 1; }
#pragma omp parallel for
    for (uint64_t i = 0; i < nv; i++) H[i] = -H[i];
    uint32_t *F = calloc((size_t)64 << 18, 4); if (!F) return 2; for (size_t i = 0; i < (size_t)64 << 18; i++) if (FST[i] != EMPTY) F[i] = ID[find(FST[i])];
    wr(nm, ".vkey", V, 8 * nv); wr(nm, ".vh", H, 8 * nv); wr(nm, ".vdeg", deg, 2 * nv); wr(nm, ".vedge", E, 8 * off[nv]); wr(nm, ".vsil", sil, 16 * nv); wr(nm, ".vfst", F, ((size_t)4 << 18) * 64);
    printf("%llu vertices, %llu letters read, %lld steps in all (%.0fs)\n", (unsigned long long)nv, (unsigned long long)off[nv], (long long)ne, now() - t0);
    return 0;
}

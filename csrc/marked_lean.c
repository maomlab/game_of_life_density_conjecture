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
   usage: marked_lean NAME LOG2CAP MAXSWEEPS      exit 0 = done, 1 = no potentials found; more than 2^28 vertices only with env ROWS=1
   NAME.vnf (int64): with ROWS=1 and 2^28 vertices or more (or FRONT=1) the vertices of .vfst get the first numbers, since Lean's table has 28 bits for them: so many of them, sorted, then the others,
          sorted; else 0 and all are sorted
   ROWS=1 (GolDensity/StripTiesRows.lean: the rows go into the blocks): .vedge, .vdeg, .vsil are not written.  The blocks are written from the vertices and the table, by whoever needs them:
          marked_lean NAME rows LEANNAME OUTDIR FIRST LAST VBLOCK PER      the modules StripLEANNAMEV<k>.lean, k = FIRST .. LAST - 1; every row is checked against the potentials on the way */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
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
static const void *map(const char *pre, const char *ext, size_t *n) {
    char nm[4096]; struct stat st; snprintf(nm, sizeof nm, "%s%s", pre, ext); const int f = open(nm, O_RDONLY); if (f < 0 || fstat(f, &st)) { fprintf(stderr, "cannot read %s\n", nm); exit(2); }
    void *p = mmap(0, st.st_size, PROT_READ, MAP_SHARED, f, 0); if (p == MAP_FAILED) { fprintf(stderr, "cannot map %s\n", nm); exit(2); } close(f); *n = st.st_size; return p;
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
/* the modules of the vertices, as search/marked_lean_export.py writes them with ROWS=1 */
static int64_t NF;                                                 /* the first NF vertices are a sorted list of their own */
static int64_t below(const uint64_t *V, int64_t lo, int64_t n, uint64_t key) { while (n > 1) { const int64_t h = n >> 1; if (V[lo + h] <= key) lo += h; n -= h; } return lo; }
static int64_t place(const uint64_t *V, int64_t nv, uint64_t key) {
    if (NF) { const int64_t i = below(V, 0, NF, key); if (V[i] == key) return i; }
    const int64_t i = NF < nv ? below(V, NF, nv - NF, key) : 0;
    if (V[i] != key) { fprintf(stderr, "missing vertex\n"); exit(2); } return i;
}
static int modules(const char *nm, char **a) {
    size_t n; const uint64_t *V = map(nm, ".vkey", &n); const int64_t nv = n / 8; const int64_t *h = map(nm, ".vh", &n); if ((int64_t)n != 8 * nv) return 2;
    { char p[4096]; snprintf(p, sizeof p, "%s.vnf", nm); if (!access(p, F_OK)) { int64_t *f = rd(nm, ".vnf", 8); NF = *f; free(f); if (NF < 0 || NF > nv) return 2; } }       /* older exports have none: all sorted */
    const char *N = a[0]; const long first = atol(a[2]), last = atol(a[3]), size = atol(a[4]), per = atol(a[5]); int bad = 0;
#pragma omp parallel for schedule(dynamic, 1) reduction(|:bad)
    for (long k = first; k < last; k++) {
        const int64_t lo0 = k * per * size, hi0 = lo0 + per * size < nv ? lo0 + per * size : nv; if (lo0 >= nv) continue;
        char fn[4096]; snprintf(fn, sizeof fn, "%s/Strip%sV%ld.lean", a[1], N, k); FILE *f = fopen(fn, "wb"); if (!f) { fprintf(stderr, "cannot write %s\n", fn); exit(2); }
        fprintf(f, "import GolDensity.Strip%s\n\n/-! Tests of `%s` (generated by `search/marked_lean_export.py`, do not edit). -/\n\nnamespace StripRegular\n\n", N, N);
        for (int64_t lo = lo0; lo < hi0; lo += size) {
            const int64_t hi = lo + size < hi0 ? lo + size : hi0;
            fprintf(f, "set_option maxRecDepth 100000 in\nnoncomputable def %s_R%lld : List ℕ := [", N, (long long)lo);
            for (int64_t i = lo; i < hi; i++) {
                uint64_t r[516]; int c = 0; uint64_t sil[4] = {0, 0, 0, 0};
                EACH(V[i], { const int64_t j = place(V, nv, to); if (h[j] + w > h[i]) bad |= 1; const uint64_t y = (uint64_t)j << 12; if (x >= 0) r[c++] = y | (uint64_t)x; else sil[-1 - x] = y; });
                for (int s = 0; s < 4; s++) r[c + s] = sil[s];
                /* c in 16 bits, then c + 4 fields of 44 bits = 11 digits each, the last field first */
                char d[4 + 11 * 516 + 1], *q = d; for (int t = c + 3; t >= 0; t--) q += sprintf(q, "%011llx", (unsigned long long)r[t]); q += sprintf(q, "%04x", c);
                q = d; while (*q == '0' && q[1]) q++;
                fprintf(f, i > lo ? ", nat_lit 0x%s" : "nat_lit 0x%s", q);           /* raw literals: 96 bytes a vertex less in the .olean (2026-12-31) */
            }
            fprintf(f, "]\nset_option maxHeartbeats 0 in\ntheorem %s_V%lld : %s.wAll %sX %s_R%lld %lld = true := by decide +kernel\n", N, (long long)lo, N, N, N, (long long)lo, (long long)lo);
        }
        fprintf(f, "\ntheorem %s_VupTo%ld (h : MPack.WUpTo %s %sX %lld) : MPack.WUpTo %s %sX %lld :=\n  ", N, k, N, N, (long long)lo0, N, N, (long long)hi0);
        for (int64_t lo = lo0; lo < hi0; lo += size) fprintf(f, "MPack.wUpTo_add (");
        fprintf(f, "h");
        for (int64_t lo = lo0; lo < hi0; lo += size) fprintf(f, ") (m := %lld) (by decide +kernel) %s_V%lld", (long long)(lo + size < hi0 ? size : hi0 - lo), N, (long long)lo);
        fprintf(f, "\n\nend StripRegular\n"); if (fclose(f)) { fprintf(stderr, "cannot write %s\n", fn); exit(2); }
    }
    if (bad) fprintf(stderr, "a row fails\n");
    return bad;
}
static int cmp(const void *a, const void *b) { const uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y; }
static int reads(int k, int g) { return k == 0 || (k == 1 ? g >= 16 : k == 2 ? 0 : g < 16); }

/* the table, the windows and what is paid */
static void load(const char *nm) {
    int32_t *t = rd(nm, ".ltab", 0); K = t[0]; TAB = t + 1; if (K >= 1 << 24) { fprintf(stderr, "too many states\n"); exit(2); }
    KIND = rd(nm, ".lkind", K); INF = rd(nm, ".linf", 4 * (size_t)K); WM = rd(nm, ".lwm", 8 * 4096); PAY = rd(nm, ".lpay", (size_t)8 << 27); PHI = rd(nm, ".lphi", 512 * (size_t)K);
    { char p[4096]; snprintf(p, sizeof p, "%s.lgt", nm); FILE *f = fopen(p, "rb"); if (f) { fclose(f); GT = rd(nm, ".lgt", (size_t)8 << 24); QT = rd(nm, ".lqt", (size_t)8 << 21); } }
    for (int x = 0; x < 512; x++) { const int c = x & 63, m = x >> 6; TOP[x] = (c & 3) | (c >> 3 & 3) << 2 | (m & 3) << 4; BOT[x] = (c >> 2 & 1) | (c >> 1 & 1) << 1 | (c >> 5 & 1) << 2 | (c >> 4 & 1) << 3 | (m >> 2 & 1) << 4 | (m >> 1 & 1) << 5; }
    for (int k = 0; k < 6; k++) for (int x = 0; x < 512; x++) { if (reads(k, TOP[x])) RT[k][x >> 6] |= 1ULL << (x & 63); if (reads(k, BOT[x])) RB[k][x >> 6] |= 1ULL << (x & 63); }
    for (int i = 0; i < 4096; i++) { unsigned o = 0; for (int z = 0; z < 8; z++) o |= WM[i] >> (8 * z) & 255; for (int b = 0; b < 8; b++) if (o >> b & 1) NX[i] |= 255ULL << (8 * b); }
}

#ifndef NO_MAIN
int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: marked_lean NAME LOG2CAP MAXSWEEPS\n"); return 2; }
    const char *nm = argv[1]; const double t0 = now(); load(nm);
    if (!strcmp(argv[2], "rows")) { if (argc != 9) { fprintf(stderr, "usage: marked_lean NAME rows LEANNAME OUTDIR FIRST LAST VBLOCK PER\n"); return 2; } return modules(nm, argv + 3); }
    const int local = getenv("ROWS") && !strcmp(getenv("ROWS"), "1");
    CAP = 1ULL << atoi(argv[2]); MASK = CAP - 1; KEY = malloc(8 * CAP); const uint64_t lim = CAP / 10 * 7; uint64_t *V = malloc(8 * lim), nv = 0; if (!KEY || !V) return 2;
#pragma omp parallel for
    for (uint64_t i = 0; i < CAP; i++) KEY[i] = EMPTY;
    uint64_t *FST = malloc(((size_t)8 << 18) * 64); if (!FST) return 2; memset(FST, 255, ((size_t)8 << 18) * 64);
    for (int w = 0; w < 1 << 18; w++) if (WM[w >> 6] >> (w & 63) & 1) for (int d = 0; d < 64; d++) {
        int32_t k = 0, q = 0; const int xs[3] = {w >> 12, (w >> 6 & 63) | (d & 7) << 6, (w & 63) | (d >> 3) << 6};
        for (int i = 0; i < 3; i++) { k = TAB[64 * (size_t)k + TOP[xs[i]]]; q = TAB[64 * (size_t)q + BOT[xs[i]]]; if (k < 0 || q < 0) { fprintf(stderr, "the table rejects a start\n"); return 2; } }
        const uint64_t key = pair(k, q); FST[64 * (size_t)w + d] = key; if (insert(key)) V[nv++] = key;
    }
    const uint64_t starts = nv; int64_t ne = 0; uint64_t lo = 0;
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
    if (nv >= 1ULL << (local ? 32 : 28)) { fprintf(stderr, "more than 2^%d vertices\n", local ? 32 : 28); return 2; }
    if (argc > 4) return 0;
    NF = local && (nv >= 1ULL << 28 || getenv("FRONT")) ? (int64_t)starts : 0;
    if (NF) qsort(V, NF, 8, cmp);
    qsort(V + NF, nv - NF, 8, cmp); ID = malloc(4 * CAP); H = calloc(nv, 8); uint8_t *act = malloc(nv); if (!ID || !H || !act) return 2;
#pragma omp parallel for
    for (uint64_t i = 0; i < nv; i++) ID[find(V[i])] = (uint32_t)i;
    if (getenv("START") && *getenv("START")) {                       /* START=file (int64 pairs: a << 25 | b, potential as -h): a start from the exact stage, only a hint; what it does not know begins far below */
        size_t len; const int64_t *p = map(getenv("START"), "", &len); const int64_t n = len / 16; int64_t low = 0, hit = 0;
#pragma omp parallel for reduction(min:low)
        for (int64_t i = 0; i < n; i++) if (p[2 * i + 1] < low) low = p[2 * i + 1];
        low -= 1LL << 45;
#pragma omp parallel for
        for (uint64_t i = 0; i < nv; i++) H[i] = low;
#pragma omp parallel for reduction(+:hit)
        for (int64_t i = 0; i < n; i++) { const uint64_t k = pair((uint64_t)p[2 * i] >> 25, (uint64_t)p[2 * i] & 0x1FFFFFF); uint64_t s = slot(k); while (KEY[s] != EMPTY && KEY[s] != k) s = (s + 1) & MASK; if (KEY[s] == k) { H[ID[s]] = p[2 * i + 1]; hit++; } }
        fprintf(stderr, "start given for %lld vertices of %lld (%.0fs)\n", (long long)hit, (long long)n, now() - t0); munmap((void *)p, len);
    }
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
    int64_t letters = 0;
    if (local) {
        int64_t bad = 0;
#pragma omp parallel for schedule(dynamic, 4096) reduction(+:bad, letters)
        for (uint64_t i = 0; i < nv; i++) EACH(V[i], { bad += H[i] + w > H[ID[find(to)]]; letters += x >= 0; });
        if (bad) { fprintf(stderr, "%lld steps fail\n", (long long)bad); return 1; }
    } else {
    uint16_t *deg = calloc(nv, 2); uint32_t *sil = calloc(4 * nv, 4); uint64_t *off = malloc(8 * (nv + 1)); int64_t bad = 0; if (!deg || !sil || !off) return 2;
#pragma omp parallel for schedule(dynamic, 4096)
    for (uint64_t i = 0; i < nv; i++) { int n = 0; EACH(V[i], { (void)to; n += x >= 0; }); deg[i] = n; }
    off[0] = 0; for (uint64_t i = 0; i < nv; i++) off[i + 1] = off[i] + deg[i];
    uint64_t *E = malloc(8 * off[nv] + 8); if (!E) return 2;
#pragma omp parallel for schedule(dynamic, 4096) reduction(+:bad)
    for (uint64_t i = 0; i < nv; i++) { uint64_t p = off[i]; EACH(V[i], { const uint64_t g = ID[find(to)]; bad += H[i] + w > H[g]; if (x >= 0) E[p++] = (uint64_t)x | g << 12; else sil[4 * i + (-1 - x)] = (uint32_t)g; }); }
    if (bad) { fprintf(stderr, "%lld steps fail\n", (long long)bad); return 1; }
    letters = off[nv]; wr(nm, ".vdeg", deg, 2 * nv); wr(nm, ".vedge", E, 8 * off[nv]); wr(nm, ".vsil", sil, 16 * nv);
    }
#pragma omp parallel for
    for (uint64_t i = 0; i < nv; i++) H[i] = -H[i];
    uint32_t *F = calloc((size_t)64 << 18, 4); if (!F) return 2; for (size_t i = 0; i < (size_t)64 << 18; i++) if (FST[i] != EMPTY) F[i] = ID[find(FST[i])];
    wr(nm, ".vkey", V, 8 * nv); wr(nm, ".vh", H, 8 * nv); wr(nm, ".vfst", F, ((size_t)4 << 18) * 64); wr(nm, ".vnf", &NF, 8);
    printf("%llu vertices, %llu letters read, %lld steps in all (%.0fs)\n", (unsigned long long)nv, (unsigned long long)letters, (long long)ne, now() - t0);
    return 0;
}
#endif

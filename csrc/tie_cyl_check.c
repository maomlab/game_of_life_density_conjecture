/* A tie in time against every configuration of vertical period n, of any length: independent check in whole numbers (2026-12-30, ROADMAP H.7).
   It shares no code with csrc/tie_cyl.cu, and its states are others: what the next column needs of the past is x on three columns, y = F(x) on two and z = F(y) on one,
       s = (c4 c5 c6 | y3 y4 | z3),   from which y5 = F(c4 c5 c6) and z4 = F(y3 y4 y5) follow; only states that occur are kept, up to turning the cylinder and its mirror image.
   The column c7 gives y6 = F(c5 c6 c7), z5 = F(y4 y5 y6), pays
       w = sum over the rows of  x5 + y5 - 1 + T(x-block at 5, y-block at 5) - T(y-block at 4, z-block at 4)          (times 2^20)
   and leads to (c5 c6 c7 | y4 y5 | z4).  Along a word of columns the w add up to the sum of e = x + F(x) - 1 + T(x, F(x)) - T(F(x), F(F(x))) but for the ends.
   HOLDS: some V >= 0 on the states has V(target) >= V(s) + w for every step.  Then the mean of e is at most 0 on every configuration of vertical period n, whatever happens along the strip,
   the terms T cancel over the generations, and the density averaged over time is at most 1/2.
   usage: tie_cyl_check T n SLOTS [EPS]     SLOTS: size of the hash table, or its logarithm (up to 40); T: 2^18 int32 by x-block | y-block << 9, cell (row r, column c) of a block at bit 3 r + c; T must not change when a block pair is turned upside down (tested)
   exit 0: holds, 1: not shown, 2: error.     build: gcc -O3 -march=haswell -fopenmp -o bin/tie_cyl_check csrc/tie_cyl_check.c */
#define _GNU_SOURCE
#include <omp.h>
#include <sys/mman.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64;
static int n, S, ONE;      /* ONE: T reads its first block only (a tie on one 3 x 3 block), so z plays no part and is left out of the states */
 static int32_t *T, *V; static uint8_t *F; static u64 *H, CAP;
static uint8_t G[16][128]; static uint32_t *BEST; static uint16_t *WHO; static uint16_t (*ROW)[7];      /* the group on columns; the least image of a triple of columns and the elements that reach it; block codes of a triple by rows */
#define F3(a, b, c) F[((size_t)(a) << n | (size_t)(b)) << n | (size_t)(c)]
#define I3(a, b, c) (((size_t)(a) << n | (size_t)(b)) << n | (size_t)(c))
static void *room(u64 bytes) { void *p = mmap(0, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (p == MAP_FAILED) return 0; madvise(p, bytes, MADV_HUGEPAGE); return p; }      /* zeros */
static u64 mix(u64 x) { x ^= x >> 32; x *= 0xd6e8feb86659fd93ULL; x ^= x >> 32; x *= 0xd6e8feb86659fd93ULL; return x ^ x >> 32; }
#define SLOT(k) ((u64)((unsigned __int128)mix(k) * CAP >> 64))
#define NEXT(h) if (++h == CAP) h = 0
static u64 find(u64 k) { u64 h = SLOT(k); while (H[h] != k + 1) NEXT(h); return h; }
static u64 insert(u64 k) {                                                 /* the slot + 1 if the state is new, else 0 */
    u64 h = SLOT(k);
    for (;;) { u64 v = __atomic_load_n(&H[h], __ATOMIC_RELAXED); if (v == k + 1) return 0;
        if (!v) { u64 z = 0; if (__atomic_compare_exchange_n(&H[h], &z, k + 1, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return h + 1; if (z == k + 1) return 0; }
        NEXT(h); }
}
static inline u64 canon(int a, int b, int c, int d, int e, int f) {      /* the least image of the state under the 2 n symmetries */
    const size_t t = I3(a, b, c); u64 lo = ~0ULL;
    for (int g = 0; g < 2 * n; g++) if (WHO[t] >> g & 1) { const u64 r = I3(G[g][d], G[g][e], G[g][f]); if (r < lo) lo = r; }
    return (u64)BEST[t] << 3 * n | lo;
}
static inline int pays(size_t p, size_t q) { int s = 0; for (int r = 0; r < n; r++) s += T[ROW[p][r] | (uint32_t)ROW[q][r] << 9]; return s; }
int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: tie_cyl_check T n SLOTS\n"); return 2; }
    n = atoi(argv[2]); S = 1 << n; if (n < 3 || n > 7) return 2;
    T = malloc(4 << 18); FILE *f = fopen(argv[1], "rb"); if (!f || fread(T, 4, 1 << 18, f) != 1 << 18) { fprintf(stderr, "cannot read T\n"); return 2; } fclose(f);
    for (uint32_t w = 0; w < 1u << 18; w++) { uint32_t u = 0; for (int i = 0; i < 18; i++) if (w >> i & 1) { const int g = i / 9, r = i % 9 / 3, c = i % 3; u |= 1u << (9 * g + 3 * (2 - r) + c); }
        if (T[w] != T[u]) { printf("T changes when it is turned upside down\n"); return 2; } if (T[w] > 1 << 24 || T[w] < -(1 << 24)) return 2; }
    ONE = 1; for (uint32_t w = 0; w < 1u << 18; w++) if (T[w] != T[w & 511]) { ONE = 0; break; }
    const int eps = argc > 4 ? (int)(atof(argv[4]) * n * (1 << 20)) : 0;       /* rounded down: the mean of e is shown to be at most EPS */
    const size_t s3 = (size_t)1 << 3 * n; F = malloc(s3); ROW = malloc(s3 * sizeof *ROW); BEST = malloc(4 * s3); WHO = malloc(2 * s3);
    for (int g = 0; g < 2 * n; g++) for (int c = 0; c < S; c++) { int o = 0; for (int r = 0; r < n; r++) if (c >> r & 1) o |= 1 << (g < n ? (r + g) % n : (n - 1 - r + g) % n); G[g][c] = (uint8_t)o; }
    #pragma omp parallel for collapse(3)
    for (int a = 0; a < S; a++) for (int b = 0; b < S; b++) for (int c = 0; c < S; c++) {
        const size_t t = I3(a, b, c); int y = 0;
        for (int r = 0; r < n; r++) {                                       /* rows r - 1, r, r + 1 of the three columns, the row above being r - 1 */
            int w = 0; for (int i = 0; i < 3; i++) { const int q = (r + i + n - 1) % n; w |= ((a >> q & 1) | (b >> q & 1) << 1 | (c >> q & 1) << 2) << 3 * i; }
            ROW[t][r] = (uint16_t)w; const int alive = w >> 4 & 1, around = __builtin_popcount((unsigned)w) - alive; if (around == 3 || (alive && around == 2)) y |= 1 << r;
        }
        F[t] = (uint8_t)y; uint32_t lo = ~0u; uint16_t who = 0;
        for (int g = 0; g < 2 * n; g++) { const uint32_t i = (uint32_t)I3(G[g][a], G[g][b], G[g][c]); if (i < lo) { lo = i; who = 0; } if (i == lo) who |= (uint16_t)(1 << g); }
        BEST[t] = lo; WHO[t] = who;
    }
    const double size = atof(argv[3]); CAP = size <= 40 ? 1ULL << (int)size : (u64)size;      /* 13 bytes a slot; n = 6 needs 2.5e8 slots, n = 7 about 8e9 */
    const u64 most = CAP / 100 * 88;
    H = room(CAP * 8); V = room(CAP * 4); uint8_t *NEW = room(CAP); if (!H || !V || !NEW) { fprintf(stderr, "out of memory\n"); return 2; }
    const double t0 = omp_get_wtime(); u64 ns = 1; volatile int full = 0;
    NEW[insert(0) - 1] = 1;                                                 /* the empty strip: from it every word of columns is read, so every state that occurs is found */
    #define PARTS(k) const int c4 = (int)((k) >> 5 * n) & (S - 1), c5 = (int)((k) >> 4 * n) & (S - 1), c6 = (int)((k) >> 3 * n) & (S - 1), y3 = (int)((k) >> 2 * n) & (S - 1), y4 = (int)((k) >> n) & (S - 1), z3 = (int)(k) & (S - 1); \
        const int y5 = F3(c4, c5, c6), z4 = ONE ? 0 : F3(y3, y4, y5)
    for (u64 done = 1; done && !full;) {                                    /* NEW: found, its steps not looked at yet */
        done = 0;
        #pragma omp parallel for schedule(dynamic, 65536) reduction(+ : done)
        for (u64 i = 0; i < CAP; i++) { if (full || !__atomic_load_n(&NEW[i], __ATOMIC_ACQUIRE)) continue;
            NEW[i] = 0; done++; const u64 key = __atomic_load_n(&H[i], __ATOMIC_RELAXED) - 1; PARTS(key); (void)z3;
            for (int c7 = 0; c7 < S; c7++) { const u64 h = insert(canon(c5, c6, c7, y4, y5, z4)); if (h) { __atomic_store_n(&NEW[h - 1], 1, __ATOMIC_RELEASE); if (__atomic_add_fetch(&ns, 1, __ATOMIC_RELAXED) > most) { full = 1; break; } } } }      /* a full table would be searched for ever */
    }
    if (full) { printf("more than %llu states; a larger table is needed\n", (unsigned long long)most); return 2; }
    printf("vertical period %d: %llu states up to symmetry, %llu steps (%.0fs)\n", n, (unsigned long long)ns, (unsigned long long)ns << n, omp_get_wtime() - t0); fflush(stdout);
    #pragma omp parallel for
    for (u64 i = 0; i < CAP; i++) NEW[i] = H[i] != 0;                       /* from here on: raised since its steps were last looked at */
    int all = 1;                                                            /* the pass that decides looks at every step of every state */
    int32_t top = 0; int wild = 0;                                          /* a step pays less than 2^28 and nothing above 2^30 is stored, so no sum can wrap */
    for (int sweep = 1; sweep <= 100000; sweep++) {
        u64 up = 0;
        #pragma omp parallel for schedule(dynamic, 4096) reduction(+ : up) reduction(max : top)
        for (u64 at = 0; at < CAP; at++) {
            if (!H[at] || (!all && !__atomic_load_n(&NEW[at], __ATOMIC_RELAXED))) continue;
            __atomic_store_n(&NEW[at], 0, __ATOMIC_SEQ_CST);
            const u64 key = H[at] - 1; PARTS(key); const int32_t v = __atomic_load_n(&V[at], __ATOMIC_SEQ_CST); int32_t pay[128]; u64 have[2] = {0, 0};
            const size_t x5 = I3(c4, c5, c6), y34 = I3(y3, y4, y5); const int count = __builtin_popcount((unsigned)c5) + __builtin_popcount((unsigned)y5) - n;
            for (int c7 = 0; c7 < S; c7++) {
                const int y6 = F3(c5, c6, c7);
                if (!(have[y6 >> 6] >> (y6 & 63) & 1)) { have[y6 >> 6] |= 1ULL << (y6 & 63); const int z5 = ONE ? 0 : F3(y4, y5, y6); pay[y6] = count * (1 << 20) + pays(x5, I3(y4, y5, y6)) - pays(y34, I3(z3, z4, z5)) - eps; }
                const int32_t to = v + pay[y6]; if (to <= 0) continue; if (to > 1 << 30) { wild = 1; continue; }
                const u64 h = find(canon(c5, c6, c7, y4, y5, z4)); int32_t *p = &V[h], old = __atomic_load_n(p, __ATOMIC_RELAXED);
                while (old < to) if (__atomic_compare_exchange_n(p, &old, to, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) { up++; __atomic_store_n(&NEW[h], 1, __ATOMIC_SEQ_CST); break; }
                if (to > top) top = to;
            }
        }
        if (sweep <= 3 || sweep % 10 == 0 || !up) printf("sweep %d%s: %llu potentials raised, the largest is %.4f (%.0fs)\n", sweep, all ? " over every step" : "", (unsigned long long)up, top / 1048576.0, omp_get_wtime() - t0), fflush(stdout);
        if (wild || top > 1 << 29) { printf("NOT SHOWN: the potentials grow without end\n"); return 1; }
        if (up || !all) { all = !up; continue; }
        { printf("HOLDS: every configuration of vertical period %d has long-time density at most 1/2%s%s (every step in whole numbers, tie %s%s)\n", n, eps ? " + half of " : "", eps ? argv[4] : "", argv[1], ONE ? ", a function of one 3 x 3 block" : ""); return 0; }
    }
    printf("NOT SHOWN: not settled\n"); return 1;
}

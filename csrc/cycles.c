/* All cycles of Life on the twisted torus Z^2 / <(a,0),(s,b)> (N = a*b cells, N <= 32).
   Prints the maximum average density over cycles, and every cycle with average density > 1/2.
   Also records single-phase maxima (Elkies' questions): the densest phase of any cycle, the
   densest phase of a period-2 cycle, and the densest phase for each period; prints every
   period-2 cycle with a phase above 1/2 (P2PHASE) and every cycle with a phase above 3/4
   (PHASE34).  With DUMP_HALF=1 in the environment, prints every cycle of average density
   exactly 1/2 (HALF lines), for use as defect backgrounds.
   With DEFECTS=1 (2026-12-27): one more line per lattice about time defects, the cells where F(F(x)) != x ([AP] A.1): the
   number of cycles with defects, those of density exactly 1/2 among them (HALFDEF lines give each), and the cycle with
   defects whose ratio (2 pop - p N) / defects is largest; minus that ratio is the best beta of the Peierls inequality in time.
   usage: cycles a b s */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int a, b, s, N;
static uint8_t *T;   /* T[(up<<2a)|(mid<<a)|down] = next mid row */

static int getb(uint32_t r, int i) { i = ((i % a) + a) % a; return (r >> i) & 1; }
static uint32_t rotr(uint32_t r, int k) {   /* out bit i = r bit (i+k) mod a */
    uint32_t o = 0;
    for (int i = 0; i < a; i++) o |= (uint32_t)getb(r, i + k) << i;
    return o;
}
static uint32_t rotup[256], rotdn[256];

static uint32_t MASK;
static inline uint32_t rotk(uint32_t r, int k) { k = ((k % a) + a) % a; return k == 0 ? r : (((r >> k) | (r << (a - k))) & MASK); }
static inline uint32_t step_bs(uint32_t x) {   /* bit-sliced fallback for a > 8 */
    uint32_t mask = MASK, y = 0;
    for (int j = 0; j < b; j++) {
        uint32_t mid = (x >> (j * a)) & mask, up, dn;
        if (j > 0) up = (x >> ((j - 1) * a)) & mask; else up = rotk((x >> ((b - 1) * a)) & mask, s);
        if (j < b - 1) dn = (x >> ((j + 1) * a)) & mask; else dn = rotk(x & mask, -s);
        uint32_t in[8] = { rotk(up, -1), up, rotk(up, 1), rotk(mid, -1), rotk(mid, 1), rotk(dn, -1), dn, rotk(dn, 1) };
        uint32_t s0 = 0, s1 = 0, s2 = 0;
        for (int k = 0; k < 8; k++) { uint32_t c0 = s0 & in[k]; s0 ^= in[k]; uint32_t c1 = s1 & c0; s1 ^= c0; s2 ^= c1; }
        y |= ((s1 & ~s2) & (s0 | mid)) << (j * a);
    }
    return y;
}
static inline uint32_t step(uint32_t x) {
    if (a > 8) return step_bs(x);
    uint32_t mask = (1u << a) - 1, y = 0;
    for (int j = 0; j < b; j++) {
        uint32_t mid = (x >> (j * a)) & mask;
        uint32_t up, dn;
        /* row j-1 */
        if (j > 0) up = (x >> ((j - 1) * a)) & mask; else up = rotup[(x >> ((b - 1) * a)) & mask];
        if (j < b - 1) dn = (x >> ((j + 1) * a)) & mask; else dn = rotdn[x & mask];
        y |= (uint32_t)T[(up << (2 * a)) | (mid << a) | dn] << (j * a);
    }
    return y;
}

int main(int argc, char **argv) {
    a = atoi(argv[1]); b = atoi(argv[2]); s = atoi(argv[3]); N = a * b;
    if (N > 32) { fprintf(stderr, "too big\n"); return 1; }
    MASK = (a == 32) ? 0xffffffffu : ((1u << a) - 1);
    /* (i, -1) == (i + s, b-1): row -1 = row b-1 rotated by s;  (i, b) == (i - s, 0) */
    if (a <= 8) for (uint32_t r = 0; r < (1u << a); r++) { rotup[r] = rotr(r, s); rotdn[r] = rotr(r, -s); }
    size_t TS = a <= 8 ? (size_t)1 << (3 * a) : 1;
    T = malloc(TS);
    for (size_t k = 0; a <= 8 && k < TS; k++) {
        uint32_t up = k >> (2 * a), mid = (k >> a) & ((1u << a) - 1), dn = k & ((1u << a) - 1);
        uint32_t o = 0;
        for (int i = 0; i < a; i++) {
            int c = getb(up, i - 1) + getb(up, i) + getb(up, i + 1) + getb(mid, i - 1) + getb(mid, i + 1)
                  + getb(dn, i - 1) + getb(dn, i) + getb(dn, i + 1);
            int cur = getb(mid, i);
            if (c == 3 || (cur && c == 2)) o |= 1u << i;
        }
        T[k] = o;
    }
    if (argc > 4) { uint32_t x = strtoul(argv[4], 0, 10); printf("%u\n", step(x)); return 0; }
    uint64_t NS = (uint64_t)1 << N;
    uint32_t *succ = malloc(NS * sizeof(uint32_t));
    uint8_t *col = calloc(NS, 1);
    if (!succ || !col) { fprintf(stderr, "oom\n"); return 1; }
    for (uint64_t x = 0; x < NS; x++) succ[x] = step((uint32_t)x);
    size_t cap = 1 << 20, len;
    uint32_t *stk = malloc(cap * sizeof(uint32_t));
    double best = -1; uint64_t bestp = 0; uint32_t bestx = 0;
    int maxph = -1, maxph2 = -1; uint64_t maxphp = 0; uint32_t maxphx = 0, maxph2x = 0;
    enum { PMAX = 64 };
    int phbyp[PMAX + 1]; for (int k = 0; k <= PMAX; k++) phbyp[k] = -1;
    int dumphalf = getenv("DUMP_HALF") != NULL;
    int dumpbest = getenv("DUMP_BEST") != NULL;   /* per period: densest cycle and densest phase */
    int dumpact = getenv("DUMP_ACT") != NULL;     /* every cycle: period, live cells, flips */
    uint64_t bavg[PMAX + 1]; int bavgph[PMAX + 1], bph[PMAX + 1]; uint64_t bphavg[PMAX + 1];
    uint32_t bavgx[PMAX + 1], bphx[PMAX + 1];
    for (int k = 0; k <= PMAX; k++) { bavg[k] = 0; bavgph[k] = -1; bph[k] = -1; bphavg[k] = 0; }
    int dodef = getenv("DEFECTS") != NULL; uint64_t ndef = 0, nhalfdef = 0, rp = 0, rd = 1; int64_t rn = -((int64_t)1 << 40); uint32_t rx = 0;
    uint64_t ncyc = 0, nhalf = 0, nhalfosc = 0, ncycstates = 0;
    for (uint64_t x0 = 0; x0 < NS; x0++) {
        if (col[x0]) continue;
        len = 0;
        uint32_t x = (uint32_t)x0;
        while (!col[x]) {
            col[x] = 1;
            if (len == cap) { cap *= 2; stk = realloc(stk, cap * sizeof(uint32_t)); }
            stk[len++] = x;
            x = succ[x];
        }
        if (col[x] == 1) {   /* new cycle through x */
            uint64_t p = 0, pop = 0; uint32_t y = x;
            int mp = 0; uint32_t mx = x; uint64_t flips = 0, def = 0;
            do {
                int c = __builtin_popcount(y);
                pop += c; p++;
                if (c > mp) { mp = c; mx = y; }
                flips += __builtin_popcount(y ^ succ[y]);
                if (dodef) def += __builtin_popcount(y ^ succ[succ[y]]);
                y = succ[y];
            } while (y != x);
            if (def) {
                int64_t exc = 2 * (int64_t)pop - (int64_t)(p * N);
                ndef++;
                if (exc == 0) { nhalfdef++; printf("HALFDEF a=%d b=%d s=%d p=%llu defects=%llu state=%u\n", a, b, s, (unsigned long long)p, (unsigned long long)def, x); }
                if ((__int128)exc * (int64_t)rd > (__int128)rn * (int64_t)def) { rn = exc; rd = def; rx = x; rp = p; }
            }
            if (dumpact)
                printf("ACT N=%d p=%llu pop=%llu flips=%llu\n", N, (unsigned long long)p,
                       (unsigned long long)pop, (unsigned long long)flips);
            if (mp > maxph) { maxph = mp; maxphp = p; maxphx = mx; }
            if (p == 2 && mp > maxph2) { maxph2 = mp; maxph2x = mx; }
            if (mp > phbyp[p < PMAX ? p : PMAX]) phbyp[p < PMAX ? p : PMAX] = mp;
            if (dumpbest && p <= PMAX) {
                if (pop > bavg[p] || (pop == bavg[p] && mp > bavgph[p])) { bavg[p] = pop; bavgph[p] = mp; bavgx[p] = mx; }
                if (mp > bph[p] || (mp == bph[p] && pop > bphavg[p])) { bph[p] = mp; bphavg[p] = pop; bphx[p] = mx; }
            }
            if (p == 2 && 2 * mp > N)
                printf("P2PHASE a=%d b=%d s=%d pop=%d state=%u\n", a, b, s, mp, mx);
            if (4 * mp > 3 * N)
                printf("PHASE34 a=%d b=%d s=%d p=%llu pop=%d state=%u\n", a, b, s,
                       (unsigned long long)p, mp, mx);
            if (dumphalf && 2 * pop == p * (uint64_t)N)
                printf("HALF a=%d b=%d s=%d p=%llu state=%u\n", a, b, s, (unsigned long long)p, x);
            ncyc++; ncycstates += p;
            /* density = pop / (p N) */
            if (2 * pop == p * (uint64_t)N) { nhalf++; if (p > 1) nhalfosc++; }
            double d = (double)pop / ((double)p * N);
            if (d > best) { best = d; bestp = p; bestx = x; }
            if (2 * pop > p * (uint64_t)N) {
                printf("COUNTEREXAMPLE a=%d b=%d s=%d p=%llu pop=%llu state=%u\n", a, b, s,
                       (unsigned long long)p, (unsigned long long)pop, x);
                fflush(stdout);
            }
        }
        for (size_t k = 0; k < len; k++) col[stk[k]] = 2;
    }
    if (dodef) {
        printf("DEFECTS a=%d b=%d s=%d N=%d cycles_with_defects=%llu of_density_half=%llu", a, b, s, N, (unsigned long long)ndef, (unsigned long long)nhalfdef);
        if (ndef) printf(" best_ratio=%lld/%llu=%.6f (p=%llu, state=%u)", (long long)rn, (unsigned long long)rd, (double)rn / rd, (unsigned long long)rp, rx);
        printf("\n");
    }
    if (dumpbest)
        for (int k = 3; k <= PMAX; k++)
            if (bph[k] >= 0)
                printf("BEST a=%d b=%d s=%d N=%d p=%d avgpop=%llu avgph=%d avgstate=%u phpop=%llu maxph=%d phstate=%u\n",
                       a, b, s, N, k, (unsigned long long)bavg[k], bavgph[k], bavgx[k],
                       (unsigned long long)bphavg[k], bph[k], bphx[k]);
    printf("lattice a=%d b=%d s=%d N=%d cycles=%llu cyclestates=%llu max_density=%.6f (p=%llu, state=%u) half_cycles=%llu half_oscillating=%llu",
           a, b, s, N, (unsigned long long)ncyc, (unsigned long long)ncycstates, best,
           (unsigned long long)bestp, bestx, (unsigned long long)nhalf, (unsigned long long)nhalfosc);
    printf(" max_phase=%d/%d (p=%llu, state=%u) max_phase_p2=%d/%d (state=%u) phase_by_p=",
           maxph, N, (unsigned long long)maxphp, maxphx, maxph2, N, maxph2x);
    for (int k = 1; k <= PMAX; k++) if (phbyp[k] >= 0) printf("%d%s:%d,", k, k == PMAX ? "+" : "", phbyp[k]);
    printf("\n");
    return 0;
}

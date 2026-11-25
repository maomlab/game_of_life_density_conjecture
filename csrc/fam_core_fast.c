/* fam_core_sym.c with cache-resident tables (same output, faster).  The partial-window test of
   pass 1 used one 128 MB table (proj[m << 18 | code]) at random addresses; here each test (position,
   window) has its own bit table over just its known cells, with the phase-exchanged window folded
   in, and tests that never fail are dropped; a full edge is one lookup in a 2^18-bit table that
   folds in the Life rule at the centre (whose 8 neighbours are the window).

   fam_core_dfs.c with the symmetries of the family: the phase exchange (U, V) -> (V, U) and the
   reversal of the word (the rotation by 180 degrees, d -> -d), which maps forward walks to backward
   ones.  Both preserve the core, so pass 1 runs the K-step searches only on states that are least in
   their orbit (at most 4 states) and adds the images of the survivors; the result is exactly
   fam_core_dfs's, with about a quarter of the searches.

   fam_core.c without the 2^(4r)-bit table, for |a| + |b| = 10 (2^40 states, 128 GB of bits).

   Pass 1 keeps the states from which a path of K valid edges leaves and into which one arrives
   (depth-first search, nothing stored); every state on a bi-infinite walk passes.  Pass 2 trims
   the sorted survivors as fam_core.c does (in place, binary search for membership).  States of
   the core only have core neighbours, so the result is exactly fam_core's.
   usage: fam_core_fast A B TABLES OUT K [THREADS] */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXTH 256                        /* most threads (per-thread arrays are static) */

static int R, NB, K;
static int wpos[9];
static uint8_t *tab;
static uint64_t mask;
static int nthreads;

static uint64_t tabv[1 << 12];          /* bit x: window x and its exchange admissible, Life at centre */

static inline uint32_t wcode(uint64_t U, uint64_t V) {
    uint32_t pa = 0;
    for (int n = 0; n < 9; n++)
        pa |= (uint32_t)((U >> (R + wpos[n])) & 1) << n | (uint32_t)((V >> (R + wpos[n])) & 1) << (n + 9);
    return pa;
}

static inline int valid(uint64_t U, uint64_t V) {
    uint32_t x = wcode(U, V);
    return (tabv[x >> 6] >> (x & 63)) & 1;
}

static int fwd(uint64_t s, int d) {
    if (!d) return 1;
    uint64_t Us = s & mask, Vs = s >> NB;
    for (int c = 0; c < 4; c++) {
        uint64_t U = Us | ((uint64_t)(c & 1) << NB), V = Vs | ((uint64_t)(c >> 1) << NB);
        if (valid(U, V) && fwd((U >> 1) | ((V >> 1) << NB), d - 1)) return 1;
    }
    return 0;
}

static int bwd(uint64_t s, int d) {
    if (!d) return 1;
    uint64_t Us = s & mask, Vs = s >> NB;
    for (int c = 0; c < 4; c++) {
        uint64_t U = (Us << 1) | (c & 1), V = (Vs << 1) | (c >> 1);
        if (valid(U, V) && bwd((U & mask) | ((V & mask) << NB), d - 1)) return 1;
    }
    return 0;
}

typedef struct { uint64_t *v; uint64_t n, cap; } vec;
static vec found[MAXTH];
static uint64_t *S, nS;
static uint8_t *alive;
static uint64_t removed[MAXTH];

static void push(vec *x, uint64_t s) {
    if (x->n == x->cap) {
        x->cap = x->cap ? 2 * x->cap : 1 << 20;
        x->v = realloc(x->v, x->cap * 8);
    }
    x->v[x->n++] = s;
}

/* Pass 1 builds the states position by position (both phases) and drops a prefix as soon as one
   of its partly known 3x3 pair windows is not the restriction of an admissible window (both phase
   orders): chk[p] lists the windows that gain position p, with a bit table over their known cells.  A state on a bi-infinite walk has all its windows admissible, so it passes. */
static int T;                            /* positions fixed by the task number */
static uint64_t next_task, ntasks;
typedef struct { int k, q[9]; uint64_t *bits; } chk_t;
static chk_t chk[64][9];                 /* position p: windows that gain a cell, minus trivial ones */
static int nchk[64];

static inline int place_ok(int p, uint64_t U, uint64_t V) {
    for (int t = 0; t < nchk[p]; t++) {
        const chk_t *c = &chk[p][t];
        uint32_t i = 0;
        for (int k = 0; k < c->k; k++)
            i |= (uint32_t)((U >> c->q[k]) & 1) << k | (uint32_t)((V >> c->q[k]) & 1) << (k + c->k);
        if (!((c->bits[i >> 6] >> (i & 63)) & 1)) return 0;
    }
    return 1;
}

static inline uint64_t revw(uint64_t w) {
    uint64_t o = 0;
    for (int k = 0; k < NB; k++) o |= ((w >> k) & 1) << (NB - 1 - k);
    return o;
}

static void enumerate(int t, int p, uint64_t U, uint64_t V) {
    if (p == NB) {
        uint64_t rU = revw(U), rV = revw(V);
        uint64_t im[4] = {U | (V << NB), V | (U << NB), rU | (rV << NB), rV | (rU << NB)};
        uint64_t s = im[0];
        for (int k = 1; k < 4; k++) if (im[k] < s) return;      /* not the least of its orbit */
        if (fwd(s, K) && bwd(s, K))
            for (int k = 0; k < 4; k++) {
                int dup = 0;
                for (int k2 = 0; k2 < k; k2++) dup |= im[k2] == im[k];
                if (!dup) push(&found[t], im[k]);
            }
        return;
    }
    for (int c = 0; c < 4; c++) {
        uint64_t U2 = U | ((uint64_t)(c & 1) << p), V2 = V | ((uint64_t)(c >> 1) << p);
        if (place_ok(p, U2, V2)) enumerate(t, p + 1, U2, V2);
    }
}

static void *pass1(void *arg) {
    int t = (int)(intptr_t)arg;
    for (;;) {
        uint64_t task = __atomic_fetch_add(&next_task, 1, __ATOMIC_RELAXED);
        if (task >= ntasks) break;
        uint64_t U = 0, V = 0;
        int p, good = 1;
        for (p = 0; p < T && good; p++) {
            U |= ((task >> (2 * p)) & 1) << p;
            V |= ((task >> (2 * p + 1)) & 1) << p;
            good = place_ok(p, U, V);
        }
        if (good) enumerate(t, T, U, V);
    }
    return NULL;
}

static inline int64_t find(uint64_t s) {
    uint64_t lo = 0, hi = nS;
    while (lo < hi) {
        uint64_t m = (lo + hi) >> 1;
        if (S[m] < s) lo = m + 1;
        else hi = m;
    }
    return lo < nS && S[lo] == s ? (int64_t)lo : -1;
}

static inline int is_alive(uint64_t s) {
    int64_t i = find(s);
    return i >= 0 && __atomic_load_n(&alive[i], __ATOMIC_RELAXED);
}

static void *pass2(void *arg) {
    int t = (int)(intptr_t)arg;
    uint64_t lo = nS * t / nthreads, hi = nS * (t + 1) / nthreads, rm = 0;
    for (uint64_t i = lo; i < hi; i++) {
        if (!alive[i]) continue;
        uint64_t s = S[i], Us = s & mask, Vs = s >> NB;
        int out = 0, in = 0;
        for (int c = 0; c < 4 && !out; c++) {
            uint64_t U = Us | ((uint64_t)(c & 1) << NB), V = Vs | ((uint64_t)(c >> 1) << NB);
            out = valid(U, V) && is_alive((U >> 1) | ((V >> 1) << NB));
        }
        for (int c = 0; c < 4 && out && !in; c++) {
            uint64_t U = (Us << 1) | (c & 1), V = (Vs << 1) | (c >> 1);
            in = valid(U, V) && is_alive((U & mask) | ((V & mask) << NB));
        }
        if (!(out && in)) {
            __atomic_store_n(&alive[i], 0, __ATOMIC_RELAXED);
            rm++;
        }
    }
    removed[t] = rm;
    return NULL;
}

static int cmp(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "usage: fam_core_sym A B TABLES OUT K [THREADS]\n");
        return 1;
    }
    int a = atoi(argv[1]), b = atoi(argv[2]);
    K = atoi(argv[5]);
    nthreads = argc > 6 ? atoi(argv[6]) : 8; if (nthreads < 1) nthreads = 1; if (nthreads > MAXTH) nthreads = MAXTH;
    R = abs(a) + abs(b);
    NB = 2 * R;
    mask = (1ULL << NB) - 1;
    for (int j = -1; j <= 1; j++)
        for (int i = -1; i <= 1; i++) wpos[(j + 1) * 3 + (i + 1)] = b * i - a * j;
    tab = malloc(1 << 18);
    FILE *f = fopen(argv[3], "rb");
    if (!f || fread(tab, 1, 1 << 18, f) != (1 << 18)) {
        fprintf(stderr, "cannot read %s\n", argv[3]);
        return 1;
    }
    fclose(f);
    for (uint32_t x = 0; x < (1 << 18); x++) {
        uint32_t y = (x >> 9) | ((x & 511) << 9), cnt = 0;
        for (int n = 0; n < 9; n++) if (n != 4) cnt += (x >> n) & 1;
        int lu = cnt == 3 || (((x >> 4) & 1) && cnt == 2), lv;
        cnt = 0;
        for (int n = 0; n < 9; n++) if (n != 4) cnt += (y >> n) & 1;
        lv = cnt == 3 || (((y >> 4) & 1) && cnt == 2);
        if ((tab[x] & 1) && (tab[y] & 1) && lu == ((x >> 13) & 1) && lv == ((x >> 4) & 1))
            tabv[x >> 6] |= 1ULL << (x & 63);
    }
    int ntest = 0, nkept = 0;
    for (int p = 0; p < NB; p++)
        for (int n = 0; n < 9; n++) {
            int c = p - wpos[n], kk = 0, idx[9];
            chk_t *ch = &chk[p][nchk[p]];
            for (int n2 = 0; n2 < 9; n2++)
                if (c + wpos[n2] >= 0 && c + wpos[n2] <= p) { idx[kk] = n2; ch->q[kk++] = c + wpos[n2]; }
            ch->k = kk;
            uint64_t sz = 1ULL << (2 * kk);
            uint8_t *rr = calloc(sz, 1);
            for (uint32_t x = 0; x < (1 << 18); x++)
                if (tab[x] & 1) {
                    uint32_t i = 0;
                    for (int k2 = 0; k2 < kk; k2++)
                        i |= ((x >> idx[k2]) & 1) << k2 | ((x >> (idx[k2] + 9)) & 1) << (k2 + kk);
                    rr[i] = 1;
                }
            ch->bits = calloc((sz + 63) / 64, 8);
            int all = 1;
            for (uint64_t i = 0; i < sz; i++) {
                uint64_t sw = (i >> kk) | ((i & ((1ULL << kk) - 1)) << kk);
                if (rr[i] && rr[sw]) ch->bits[i >> 6] |= 1ULL << (i & 63);
                else all = 0;
            }
            free(rr);
            ntest++;
            if (!all) { nchk[p]++; nkept++; } else free(ch->bits);
        }
    printf("  partial tests: %d of %d kept\n", nkept, ntest);
    T = NB < 8 ? NB : 8;
    ntasks = 1ULL << (2 * T);
    time_t t0 = time(NULL);
    pthread_t th[MAXTH];
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, pass1, (void *)(intptr_t)t);
    nS = 0;
    for (int t = 0; t < nthreads; t++) {
        pthread_join(th[t], NULL);
        nS += found[t].n;
    }
    S = malloc(nS * 8);
    uint64_t p = 0;
    for (int t = 0; t < nthreads; t++) {
        memcpy(S + p, found[t].v, found[t].n * 8);
        p += found[t].n;
        free(found[t].v);
    }
    qsort(S, nS, 8, cmp);
    printf("  pass 1 (K = %d): %llu states (%lds)\n", K, (unsigned long long)nS, (long)(time(NULL) - t0));
    fflush(stdout);
    alive = malloc(nS);
    memset(alive, 1, nS);
    uint64_t left = nS;
    for (int round = 0;; round++) {
        for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, pass2, (void *)(intptr_t)t);
        uint64_t rm = 0;
        for (int t = 0; t < nthreads; t++) {
            pthread_join(th[t], NULL);
            rm += removed[t];
        }
        left -= rm;
        printf("  sweep %d: %llu states kept, %llu removed (%lds)\n", round, (unsigned long long)left,
               (unsigned long long)rm, (long)(time(NULL) - t0));
        fflush(stdout);
        if (!rm) break;
    }
    f = fopen(argv[4], "wb");
    for (uint64_t i = 0; i < nS; i++)
        if (alive[i]) fwrite(&S[i], 8, 1, f);
    fclose(f);
    printf("(%d,%d): %llu states on bi-infinite walks (%lds)\n", a, b, (unsigned long long)left,
           (long)(time(NULL) - t0));
    return 0;
}

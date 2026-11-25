/* fam_core_dfs.c with the symmetries of the family: the phase exchange (U, V) -> (V, U) and the
   reversal of the word (the rotation by 180 degrees, d -> -d), which maps forward walks to backward
   ones.  Both preserve the core, so pass 1 runs the K-step searches only on states that are least in
   their orbit (at most 4 states) and adds the images of the survivors; the result is exactly
   fam_core_dfs's, with about a quarter of the searches.

   fam_core.c without the 2^(4r)-bit table, for |a| + |b| = 10 (2^40 states, 128 GB of bits).

   Pass 1 keeps the states from which a path of K valid edges leaves and into which one arrives
   (depth-first search, nothing stored); every state on a bi-infinite walk passes.  Pass 2 trims
   the sorted survivors as fam_core.c does (in place, binary search for membership).  States of
   the core only have core neighbours, so the result is exactly fam_core's.
   usage: fam_core_sym A B TABLES OUT K [THREADS] */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXTH 256                        /* most threads (per-thread arrays are static) */

static int R, NB, K;
static int off[8], wpos[9];
static uint8_t *tab;
static uint64_t mask;
static int nthreads;

static inline int nextc(uint64_t W, int c) {
    int cnt = 0;
    for (int k = 0; k < 8; k++) cnt += (W >> (R + off[k])) & 1;
    return c ? (cnt == 2 || cnt == 3) : cnt == 3;
}

static inline int valid(uint64_t U, uint64_t V) {
    int cu = (U >> R) & 1, cv = (V >> R) & 1;
    if (nextc(U, cu) != cv || nextc(V, cv) != cu) return 0;
    uint32_t pa = 0, pb = 0;
    for (int n = 0; n < 9; n++) {
        uint32_t bu = (U >> (R + wpos[n])) & 1, bv = (V >> (R + wpos[n])) & 1;
        pa |= bu << n | bv << (n + 9);
        pb |= bv << n | bu << (n + 9);
    }
    return (tab[pa] & 1) && (tab[pb] & 1);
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
   of its partly known 3x3 pair windows is not the restriction of an admissible window: proj[m << 18
   | code] says whether some admissible window agrees with code on the cells of the 9-bit mask m
   (in both phases).  A state on a bi-infinite walk has all its windows admissible, so it passes. */
static uint8_t *proj;
static int chk_c[64][9], chk_m[64][9];   /* position p: centres whose window gains a cell, known cells */
static int T;                            /* positions fixed by the task number */
static uint64_t next_task, ntasks;

static inline int partial_ok(uint64_t U, uint64_t V, int c, int m) {
    uint32_t pa = 0, pb = 0;
    for (int n = 0; n < 9; n++)
        if ((m >> n) & 1) {
            int q = c + wpos[n];
            uint32_t bu = (U >> q) & 1, bv = (V >> q) & 1;
            pa |= bu << n | bv << (n + 9);
            pb |= bv << n | bu << (n + 9);
        }
    return proj[(uint64_t)m << 18 | pa] && proj[(uint64_t)m << 18 | pb];
}

static inline int place_ok(int p, uint64_t U, uint64_t V) {
    for (int k = 0; k < 9; k++)
        if (!partial_ok(U, V, chk_c[p][k], chk_m[p][k])) return 0;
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
    int k = 0;
    for (int di = -1; di <= 1; di++)
        for (int dj = -1; dj <= 1; dj++)
            if (di || dj) off[k++] = b * di - a * dj;
    for (int j = -1; j <= 1; j++)
        for (int i = -1; i <= 1; i++) wpos[(j + 1) * 3 + (i + 1)] = b * i - a * j;
    tab = malloc(1 << 18);
    FILE *f = fopen(argv[3], "rb");
    if (!f || fread(tab, 1, 1 << 18, f) != (1 << 18)) {
        fprintf(stderr, "cannot read %s\n", argv[3]);
        return 1;
    }
    fclose(f);
    proj = calloc((size_t)512 << 18, 1);
    for (uint32_t x = 0; x < (1 << 18); x++)
        if (tab[x] & 1)
            for (uint32_t m = 0; m < 512; m++) proj[(uint64_t)m << 18 | (x & (m | m << 9))] = 1;
    for (int p = 0; p < NB; p++)
        for (int n = 0; n < 9; n++) {
            int c = p - wpos[n], m = 0;
            for (int n2 = 0; n2 < 9; n2++)
                if (c + wpos[n2] >= 0 && c + wpos[n2] <= p) m |= 1 << n2;
            chk_c[p][n] = c;
            chk_m[p][n] = m;
        }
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

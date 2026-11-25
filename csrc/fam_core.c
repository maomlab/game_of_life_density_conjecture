/* States of a translation family's de Bruijn graph that lie on bi-infinite walks.

   The family of a primitive (a, b) (p2_glue_family.py): a state is 2r consecutive cells of both
   phase words (r = |a| + |b|; bits 0..2r-1 phase 0, bits 2r..4r-1 phase 1), an edge appends one
   cell to each word and is valid when the window of 2r + 1 cells obeys Life at its centre in both
   phases and both 3x3 pair windows at the centre are admissible.  Periodic histories are cycles,
   so only states with an in-edge and an out-edge from such states matter.  The full edge list is
   too large for r >= 8 (p2_glue_family.debruijn needs > 64 GB), so this keeps one bit per state
   (2^(4r) bits: 512 MB for r = 8, 8 GB for r = 9) and removes states without a live predecessor
   or successor, in place and in parallel, until nothing changes.  The survivors are written as
   uint64 for p2_family_core.py, which builds their edges.
   usage: fam_core A B TABLES OUT [THREADS]
     TABLES: 2^18 bytes indexed by the 18-bit pair-window code (bit k = cell PAIR[k] of
             p2_glue_cert.py), bit 0 = admissible. */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define MAXTH 256                        /* most threads (per-thread arrays are static) */

static int R, NB;            /* NB = 2r bits per phase */
static int off[8], wpos[9];  /* neighbour offsets; word offsets of the 3x3 window cells */
static uint8_t *tab;
static uint64_t *alive, nwords, mask;
static int nthreads;
static uint64_t removed[MAXTH], kept[MAXTH];

static inline int nextc(uint64_t W, int c) {
    int cnt = 0;
    for (int k = 0; k < 8; k++) cnt += (W >> (R + off[k])) & 1;
    return c ? (cnt == 2 || cnt == 3) : cnt == 3;
}

/* the window pair (U, V) of 2r + 1 cells, centre at bit r */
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

static inline int is_alive(uint64_t s) {
    return (__atomic_load_n(&alive[s >> 6], __ATOMIC_RELAXED) >> (s & 63)) & 1;
}

static inline int keep(uint64_t s) {
    uint64_t Us = s & mask, Vs = s >> NB;
    int out = 0;
    for (int c = 0; c < 4 && !out; c++) {
        uint64_t U = Us | ((uint64_t)(c & 1) << NB), V = Vs | ((uint64_t)(c >> 1) << NB);
        out = valid(U, V) && is_alive((U >> 1) | ((V >> 1) << NB));
    }
    if (!out) return 0;
    for (int c = 0; c < 4; c++) {
        uint64_t U = (Us << 1) | (c & 1), V = (Vs << 1) | (c >> 1);
        if (valid(U, V) && is_alive((U & mask) | ((V & mask) << NB))) return 1;
    }
    return 0;
}

static void *sweep(void *arg) {
    int t = (int)(intptr_t)arg;
    uint64_t lo = nwords * t / nthreads, hi = nwords * (t + 1) / nthreads, rm = 0, kp = 0;
    for (uint64_t w = lo; w < hi; w++) {
        uint64_t x = alive[w], y = x;
        while (x) {
            int bit = __builtin_ctzll(x);
            x &= x - 1;
            if (keep((w << 6) | bit)) kp++;
            else {
                y &= ~(1ULL << bit);
                __atomic_store_n(&alive[w], y, __ATOMIC_RELAXED);
                rm++;
            }
        }
    }
    removed[t] = rm;
    kept[t] = kp;
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: fam_core A B TABLES OUT [THREADS]\n");
        return 1;
    }
    int a = atoi(argv[1]), b = atoi(argv[2]);
    nthreads = argc > 5 ? atoi(argv[5]) : 8; if (nthreads < 1) nthreads = 1; if (nthreads > MAXTH) nthreads = MAXTH;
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
    nwords = (1ULL << (2 * NB)) >> 6;
    alive = malloc(nwords * 8);
    if (!alive) {
        fprintf(stderr, "out of memory\n");
        return 1;
    }
    for (uint64_t w = 0; w < nwords; w++) alive[w] = ~0ULL;
    time_t t0 = time(NULL);
    for (int round = 0;; round++) {
        pthread_t th[MAXTH];
        for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, sweep, (void *)(intptr_t)t);
        uint64_t rm = 0, kp = 0;
        for (int t = 0; t < nthreads; t++) {
            pthread_join(th[t], NULL);
            rm += removed[t];
            kp += kept[t];
        }
        printf("  sweep %d: %llu states kept, %llu removed (%lds)\n", round, (unsigned long long)kp,
               (unsigned long long)rm, (long)(time(NULL) - t0));
        fflush(stdout);
        if (!rm) break;
    }
    f = fopen(argv[4], "wb");
    uint64_t n = 0;
    for (uint64_t w = 0; w < nwords; w++)
        for (uint64_t x = alive[w]; x; x &= x - 1) {
            uint64_t s = (w << 6) | __builtin_ctzll(x);
            fwrite(&s, 8, 1, f);
            n++;
        }
    fclose(f);
    printf("(%d,%d): %llu states on bi-infinite walks (%lds)\n", a, b, (unsigned long long)n,
           (long)(time(NULL) - t0));
    return 0;
}

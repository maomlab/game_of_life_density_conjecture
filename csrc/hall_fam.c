/* The matching conjecture H1 in a translation family, on the implicit labelled graph.

   Same test as gol_density.hall.family_hall_test (read its docstring for the statement): a state
   of the family's de Bruijn graph is 2r consecutive cells (both generations), a labelled state is
   a state with a subset of its stator cells marked as members of U, and an edge is a window of
   2r + 1 cells (a core edge) with a subset of its stators; its weight is that of the centre cell:
   +1 if it is a stator in U, -1 if it is dead in both generations and has a neighbour in U.  H1
   holds in the family iff no walk from an unlabelled state to an unlabelled state has positive
   weight, i.e. the longest-path potentials from the unlabelled states (0 there, -inf elsewhere)
   stay <= 0 on the unlabelled states and converge.

   Nothing is stored per labelled edge.  The labels of state s are numbered by the bits of its
   stator mask (index = pext(label, stators)), so a labelled state is off[s] + index and the
   potentials are one byte each.  For a core edge s -> d with window stator mask W, the window
   labels are J = 0 .. 2^|W| - 1 in the same numbering: the source index is the low |stators(s)|
   bits of J and the target index is J without its lowest bit when cell 0 is a stator.

   The potentials are the largest leads (|U| - |N_D(U)| over a prefix), which stay tiny (<= 3 in
   every family tested); a value above 100 means a positive cycle (a periodic Hall violator).
   Bellman-Ford in place, threads over source states, atomic max on the targets.

   With GOL_DENSITY_DEADLINE set (deadline.h) the tool stops between passes in time for the job's
   deadline, writes CORE.hall_ADJ.ckpt and exits with code 3; the same command resumes.

   usage: hall_fam A B TABLES CORE [THREADS] [king|orth|diag] [MAXPASS]
   TABLES: the 2^18-byte table file of the closure tools (bit 0: admissible); CORE: the states of
   the core as written by fam_core_fast (uint64, generation 0 in bits 0..2r-1, generation 1 above).
   Output: one line "hall_fam (a,b): core C, labelled states L, labelled edges E, passes P,
   max deficiency D, max lead M, diverged X, holds H (Ts)". */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "deadline.h"

#define MAXTH 256
#define NEG (-128)
#define BIG 100

static int R, NB, nthreads;
static uint64_t mask;
static int wpos[9];
static uint64_t tabv[1 << 12];
static uint64_t *S, nS;                  /* core states, sorted */
static uint64_t *off;                    /* first labelled state of each core state */
static uint32_t *succ;                   /* 4 per state: index of the successor, or UINT32_MAX */
static int8_t *g;
static int noffs, offs[8];
static volatile int changed, overflow;
static uint64_t next_chunk;
#define CHUNK 4096

static inline int valid(uint64_t U, uint64_t V) {
    uint32_t x = 0;
    for (int n = 0; n < 9; n++)
        x |= (uint32_t)((U >> (R + wpos[n])) & 1) << n | (uint32_t)((V >> (R + wpos[n])) & 1) << (n + 9);
    return (tabv[x >> 6] >> (x & 63)) & 1;
}

static inline int64_t find(uint64_t s) {
    uint64_t lo = 0, hi = nS;
    while (lo < hi) {
        uint64_t m = (lo + hi) >> 1;
        if (S[m] < s) lo = m + 1; else hi = m;
    }
    return lo < nS && S[lo] == s ? (int64_t)lo : -1;
}

static inline int rank_of(uint64_t W, int pos) { return __builtin_popcountll(W & ((1ULL << pos) - 1)); }

static void *build(void *arg) {
    (void)arg;
    for (;;) {
        uint64_t c0 = __atomic_fetch_add(&next_chunk, CHUNK, __ATOMIC_RELAXED);
        if (c0 >= nS) break;
        uint64_t c1 = c0 + CHUNK < nS ? c0 + CHUNK : nS;
        for (uint64_t i = c0; i < c1; i++) {
            uint64_t Us = S[i] & mask, Vs = S[i] >> NB;
            for (int c = 0; c < 4; c++) {
                uint64_t U = Us | ((uint64_t)(c & 1) << NB), V = Vs | ((uint64_t)(c >> 1) << NB);
                int64_t d = valid(U, V) ? find((U >> 1) | ((V >> 1) << NB)) : -1;
                succ[4 * i + c] = d < 0 ? UINT32_MAX : (uint32_t)d;
            }
        }
    }
    return NULL;
}

static uint64_t edges_per_thread[MAXTH];

static void *relax(void *arg) {
    int t = (int)(intptr_t)arg;
    uint64_t ne = 0;
    for (;;) {
        uint64_t c0 = __atomic_fetch_add(&next_chunk, CHUNK, __ATOMIC_RELAXED);
        if (c0 >= nS) break;
        uint64_t c1 = c0 + CHUNK < nS ? c0 + CHUNK : nS;
        for (uint64_t i = c0; i < c1; i++) {
            uint64_t Us = S[i] & mask, Vs = S[i] >> NB, st = Us & Vs;
            int k = __builtin_popcountll(st);
            uint64_t lo = 1ULL << k;
            const int8_t *gs = g + off[i];
            int any = 0;
            for (uint64_t j = 0; j < lo && !any; j++) any = gs[j] != NEG;
            if (!any) continue;
            for (int c = 0; c < 4; c++) {
                uint32_t d = succ[4 * i + c];
                if (d == UINT32_MAX) continue;
                uint64_t U = Us | ((uint64_t)(c & 1) << NB), V = Vs | ((uint64_t)(c >> 1) << NB);
                uint64_t W = U & V;                        /* window stators (bits 0 .. 2r) */
                int kw = __builtin_popcountll(W), b0 = (int)(W & 1);
                int cr = ((W >> R) & 1) ? rank_of(W, R) : -1;
                int dead = !(((U | V) >> R) & 1);
                uint64_t nbJ = 0;
                if (dead)
                    for (int q = 0; q < noffs; q++) {
                        int p = R + offs[q];
                        if ((W >> p) & 1) nbJ |= 1ULL << rank_of(W, p);
                    }
                int8_t *gd = g + off[d];
                uint64_t nJ = 1ULL << kw;
                ne += nJ;
                for (uint64_t J = 0; J < nJ; J++) {
                    int v = gs[J & (lo - 1)];
                    if (v == NEG) continue;
                    v += (cr >= 0 ? (int)((J >> cr) & 1) : 0) - ((J & nbJ) != 0);
                    int8_t *p = gd + (J >> b0);
                    int8_t cur = __atomic_load_n(p, __ATOMIC_RELAXED);
                    while (v > cur) {
                        if (v > BIG) { overflow = 1; break; }
                        if (__atomic_compare_exchange_n(p, &cur, (int8_t)v, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
                            changed = 1;
                            break;
                        }
                    }
                }
            }
        }
    }
    edges_per_thread[t] = ne;
    return NULL;
}

static int cmp64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: hall_fam A B TABLES CORE [THREADS] [king|orth|diag] [MAXPASS]\n");
        return 1;
    }
    int a = atoi(argv[1]), b = atoi(argv[2]);
    nthreads = argc > 5 ? atoi(argv[5]) : 8;
    if (nthreads < 1) nthreads = 1;
    if (nthreads > MAXTH) nthreads = MAXTH;
    const char *adj = argc > 6 ? argv[6] : "king";
    int maxpass = argc > 7 ? atoi(argv[7]) : 2000;
    R = abs(a) + abs(b);
    NB = 2 * R;
    if (NB > 30) { fprintf(stderr, "family too large\n"); return 1; }
    mask = (1ULL << NB) - 1;
    for (int j = -1; j <= 1; j++)
        for (int i = -1; i <= 1; i++) wpos[(j + 1) * 3 + (i + 1)] = b * i - a * j;
    int adjcode;
    if (!strcmp(adj, "king")) {
        adjcode = 0;
        for (int di = -1; di <= 1; di++)
            for (int dj = -1; dj <= 1; dj++)
                if (di || dj) offs[noffs++] = b * di - a * dj;
    } else if (!strcmp(adj, "orth")) {
        adjcode = 1;
        int o[4][2] = {{1, 0}, {-1, 0}, {0, 1}, {0, -1}};
        for (int q = 0; q < 4; q++) offs[noffs++] = b * o[q][0] - a * o[q][1];
    } else if (!strcmp(adj, "diag")) {
        adjcode = 2;
        int o[4][2] = {{1, 1}, {1, -1}, {-1, 1}, {-1, -1}};
        for (int q = 0; q < 4; q++) offs[noffs++] = b * o[q][0] - a * o[q][1];
    } else {
        fprintf(stderr, "adjacency must be king, orth or diag\n");
        return 1;
    }
    uint8_t *tab = malloc(1 << 18);
    FILE *f = fopen(argv[3], "rb");
    if (!f || fread(tab, 1, 1 << 18, f) != (1 << 18)) { fprintf(stderr, "cannot read %s\n", argv[3]); return 1; }
    fclose(f);
    for (uint32_t x = 0; x < (1 << 18); x++) {                 /* as fam_core_fast: both orders admissible, */
        uint32_t y = (x >> 9) | ((x & 511) << 9), cnt = 0;      /* Life at the centre both ways */
        for (int n = 0; n < 9; n++) if (n != 4) cnt += (x >> n) & 1;
        int lu = cnt == 3 || (((x >> 4) & 1) && cnt == 2), lv;
        cnt = 0;
        for (int n = 0; n < 9; n++) if (n != 4) cnt += (y >> n) & 1;
        lv = cnt == 3 || (((y >> 4) & 1) && cnt == 2);
        if ((tab[x] & 1) && (tab[y] & 1) && lu == ((x >> 13) & 1) && lv == ((x >> 4) & 1))
            tabv[x >> 6] |= 1ULL << (x & 63);
    }
    f = fopen(argv[4], "rb");
    if (!f) { fprintf(stderr, "cannot read %s\n", argv[4]); return 1; }
    fseek(f, 0, SEEK_END);
    nS = (uint64_t)ftell(f) / 8;
    fseek(f, 0, SEEK_SET);
    S = malloc(nS * 8 + 8);
    read_all(f, S, 8, nS, argv[4]);
    fclose(f);
    if (nS >= UINT32_MAX) { fprintf(stderr, "too many core states\n"); return 1; }
    qsort(S, nS, 8, cmp64);
    time_t t0 = time(NULL);
    off = malloc((nS + 1) * 8);
    off[0] = 0;
    for (uint64_t i = 0; i < nS; i++) off[i + 1] = off[i] + (1ULL << __builtin_popcountll((S[i] & mask) & (S[i] >> NB)));
    uint64_t nL = off[nS];
    succ = malloc(nS * 4 * 4);
    g = malloc(nL);
    if (!off || !succ || !g) { fprintf(stderr, "out of memory (%llu labelled states)\n", (unsigned long long)nL); return 1; }
    pthread_t th[MAXTH];
    next_chunk = 0;
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, build, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);
    fprintf(stderr, "core %llu states, %llu labelled states (%lds)\n", (unsigned long long)nS, (unsigned long long)nL,
            (long)(time(NULL) - t0));

    char ck[4096], cktmp[4200];
    snprintf(ck, sizeof ck, "%s.hall_%s.ckpt", argv[4], adj);
    snprintf(cktmp, sizeof cktmp, "%s.tmp", ck);
    time_t stop_at = stop_at_from_env();
    long test_pass = test_stop("pass");
    int64_t hdr[7] = {0x314c4c4148LL, a, b, adjcode, (int64_t)nL, 0, 0};   /* magic, a, b, adj, nL, passes, last */
    int pass0 = 0;
    time_t last = 0;
    f = fopen(ck, "rb");
    if (f) {
        int64_t h[7];
        read_all(f, h, 8, 7, ck);
        if (h[0] != hdr[0] || h[1] != a || h[2] != b || h[3] != adjcode || h[4] != (int64_t)nL) {
            fprintf(stderr, "%s is for another run\n", ck);
            return 1;
        }
        read_all(f, g, 1, nL, ck);
        fclose(f);
        pass0 = (int)h[5];
        last = h[6];
        fprintf(stderr, "resumed from %s after %d passes\n", ck, pass0);
    } else {
        memset(g, NEG, nL);
        for (uint64_t i = 0; i < nS; i++) g[off[i]] = 0;          /* the unlabelled states */
    }
    uint64_t nE = 0;
    int pass, diverged = 0;
    for (pass = pass0; pass < maxpass; pass++) {
        if ((stop_at && last && time(NULL) + last * 11 / 10 > stop_at) || pass == test_pass) {
            hdr[5] = pass;
            hdr[6] = last;
            FILE *o = fopen(cktmp, "wb");
            if (!o) { fprintf(stderr, "cannot write %s\n", cktmp); return 1; }
            write_all(o, hdr, 8, 7, cktmp);
            write_all(o, g, 1, nL, cktmp);
            if (fclose(o) || rename(cktmp, ck)) { fprintf(stderr, "cannot write %s\n", ck); return 1; }
            printf("interrupted for the job's deadline after %d passes; checkpoint %s (%lds)\n", pass, ck,
                   (long)(time(NULL) - t0));
            return EXIT_INTERRUPTED;
        }
        time_t ts = time(NULL);
        changed = 0;
        next_chunk = 0;
        for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, relax, (void *)(intptr_t)t);
        nE = 0;
        for (int t = 0; t < nthreads; t++) { pthread_join(th[t], NULL); nE += edges_per_thread[t]; }
        last = time(NULL) - ts;
        if (pass < 3 || pass % 10 == 0)
            fprintf(stderr, "pass %d (%lds)\n", pass + 1, (long)(time(NULL) - t0));
        if (overflow) { diverged = 1; pass++; break; }
        if (!changed) { pass++; break; }
    }
    if (pass >= maxpass && changed) diverged = 1;
    int maxdef = NEG, maxlead = NEG;
    for (uint64_t i = 0; i < nS; i++) if (g[off[i]] > maxdef) maxdef = g[off[i]];
    for (uint64_t i = 0; i < nL; i++) if (g[i] > maxlead) maxlead = g[i];
    /* the edge count of the last pass skips states whose labels were all unreached; count them all */
    nE = 0;
    for (uint64_t i = 0; i < nS; i++) {
        uint64_t Us = S[i] & mask, Vs = S[i] >> NB;
        for (int c = 0; c < 4; c++)
            if (succ[4 * i + c] != UINT32_MAX) {
                uint64_t W = (Us | ((uint64_t)(c & 1) << NB)) & (Vs | ((uint64_t)(c >> 1) << NB));
                nE += 1ULL << __builtin_popcountll(W);
            }
    }
    printf("hall_fam (%d,%d) %s: core %llu, labelled states %llu, labelled edges %llu, passes %d, "
           "max deficiency %d, max lead %d, diverged %d, holds %d (%lds)\n",
           a, b, adj, (unsigned long long)nS, (unsigned long long)nL, (unsigned long long)nE, pass, maxdef, maxlead,
           diverged, !diverged && maxdef <= 0, (long)(time(NULL) - t0));
    remove(ck);
    return 0;
}

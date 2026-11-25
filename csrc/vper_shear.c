/* Density-1/2 cycles for oscillators invariant under a non-primitive vector g (a, 1).

   The shear c = i - a j, m = j maps the translation g (a, 1) to (0, g): a configuration invariant
   under it is a sequence of columns c of g cells (m mod g) over two generations, and the Moore
   neighbour (dx, dy) of a cell sits at column offset dx - a dy, row offset dy.  So the 3x3 pair window
   centred at (c, m) reads three cells in each of the rows m - 1 (offsets a-1 .. a+1), m (-1 .. 1) and
   m + 1 (-a-1 .. -a+1), and Life couples the 2r + 1 columns c - r .. c + r, r = a + 1.  An edge is a
   cyclic word of g rows of 2r + 1 cells x 2 phases whose windows centred in the middle column are
   admissible; it goes from its left 2r columns to its right 2r columns, weight = live cells of the
   middle column over both phases - g.  As in vper_tight.c (the case a = 0): Bellman-Ford from 0,
   the tight subgraph, its strongly connected components, and the window codes on density-1/2 cycles.
   usage: vper_shear A G TABLES DIR [THREADS]   (4 (a+1) g <= 32; TABLES bit 0 admissible, bit 1 allowed) */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXTH 256                        /* most threads (per-thread arrays are static) */

static int A, G, R, NC, NTH;            /* R = a + 1, NC = 2R + 1 cells per row */
static uint8_t *tab;
static int16_t *pi;
static uint64_t NKEY;
static int phase; static volatile int changed;
static uint32_t *nodes; static uint64_t nnodes; static int32_t *scc;
static int nrow;                        /* 2^(2 NC) row values */
static uint32_t *byhigh[64]; static int nbyhigh[64];   /* rows grouped by their (-a-1 .. -a+1) projection */
static uint8_t okmid[1 << 12][64];      /* (low(prev), mid(cur)) -> allowed high(next) */

static inline int cell(int r, int off, int t) { return (r >> (off + R + NC * t)) & 1; }
static inline int proj(int r, int off0) {   /* 3 cells at offsets off0 .. off0 + 2, both phases: 6 bits */
    int v = 0;
    for (int t = 0; t < 2; t++)
        for (int k = 0; k < 3; k++) v |= cell(r, off0 + k, t) << (k + 3 * t);
    return v;
}
static inline int plow(int r) { return proj(r, A - 1); }
static inline int pmid(int r) { return proj(r, -1); }
static inline int phigh(int r) { return proj(r, -A - 1); }
/* 18-bit PAIR code from the three 6-bit projections (row below, row, row above) */
static uint32_t code_of(int lo, int mi, int hi) {
    int rs[3] = {lo, mi, hi};
    uint32_t c = 0;
    for (int jj = 0; jj < 3; jj++)
        for (int t = 0; t < 2; t++)
            for (int i = 0; i < 3; i++) c |= (uint32_t)((rs[jj] >> (i + 3 * t)) & 1) << (t * 9 + 3 * jj + i);
    return c;
}
static inline int valid3(int a, int b, int c) { return okmid[plow(a) | pmid(b) << 6][phigh(c)]; }
static inline uint32_t keyL(const int *w) {   /* columns offsets -R .. R-1 of all rows, both phases */
    uint32_t k = 0; int bit = 0;
    for (int m = 0; m < G; m++)
        for (int t = 0; t < 2; t++)
            for (int off = -R; off < R; off++) k |= (uint32_t)cell(w[m], off, t) << bit++;
    return k;
}
static inline uint32_t keyR(const int *w) {
    uint32_t k = 0; int bit = 0;
    for (int m = 0; m < G; m++)
        for (int t = 0; t < 2; t++)
            for (int off = -R + 1; off <= R; off++) k |= (uint32_t)cell(w[m], off, t) << bit++;
    return k;
}
static int64_t find_node(uint32_t k) {
    uint64_t lo = 0, hi = nnodes;
    while (lo < hi) { uint64_t m = (lo + hi) / 2; if (nodes[m] < k) lo = m + 1; else hi = m; }
    return (lo < nnodes && nodes[lo] == k) ? (int64_t)lo : -1;
}

typedef struct { int id; uint64_t words, cnt; uint32_t *bL, *bR; uint64_t nb, cap; uint8_t win[1 << 18]; } job;

static void leaf(job *J, const int *w) {
    uint32_t L = keyL(w), Rk = keyR(w);
    int live = 0;
    for (int m = 0; m < G; m++) live += cell(w[m], 0, 0) + cell(w[m], 0, 1);
    int wt = live - G;
    J->words++;
    if (phase == 0) {
        int v = pi[L] + wt;
        int16_t cur = __atomic_load_n(&pi[Rk], __ATOMIC_RELAXED);
        while (v > cur) {
            if (v > 32000) { fprintf(stderr, "positive cycle: density above 1/2\n"); exit(2); }
            if (__atomic_compare_exchange_n(&pi[Rk], &cur, (int16_t)v, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) { changed = 1; break; }
        }
        return;
    }
    if (pi[Rk] != pi[L] + wt) return;
    if (phase == 1) {
        if (J->nb == J->cap) { J->cap = J->cap ? 2 * J->cap : 1 << 16; J->bL = realloc(J->bL, J->cap * 4); J->bR = realloc(J->bR, J->cap * 4); }
        J->bL[J->nb] = L; J->bR[J->nb] = Rk; J->nb++;
        return;
    }
    int64_t a = find_node(L), b = find_node(Rk);
    if (a < 0 || b < 0 || scc[a] < 0 || scc[a] != scc[b]) return;
    J->cnt++;
    for (int m = 0; m < G; m++)
        J->win[code_of(plow(w[(m + G - 1) % G]), pmid(w[m]), phigh(w[(m + 1) % G]))] = 1;
}

static void dfs(job *J, int *w, int d) {
    if (d == G) {
        if (!valid3(w[G - 2], w[G - 1], w[0]) || !valid3(w[G - 1], w[0], w[1])) return;
        leaf(J, w);
        return;
    }
    int key = plow(w[d - 2]) | pmid(w[d - 1]) << 6;
    for (int h = 0; h < 64; h++) {
        if (!okmid[key][h]) continue;
        for (int k = 0; k < nbyhigh[h]; k++) { w[d] = byhigh[h][k]; dfs(J, w, d + 1); }
    }
}

static uint64_t next_item;
static void *run(void *arg) {
    job *J = arg;
    int w[64];
    for (;;) {
        uint64_t it = __atomic_fetch_add(&next_item, 1, __ATOMIC_RELAXED);
        if (it >= (uint64_t)nrow * nrow) break;
        w[0] = (int)(it / nrow); w[1] = (int)(it % nrow);
        if (G == 2) { if (valid3(w[1], w[0], w[1]) && valid3(w[0], w[1], w[0])) leaf(J, w); continue; }
        dfs(J, w, 2);
    }
    return NULL;
}
static uint64_t pass(job *J, int ph) {
    phase = ph; changed = 0; next_item = 0;
    pthread_t th[MAXTH];
    for (int i = 0; i < NTH; i++) { J[i].words = 0; J[i].cnt = 0; pthread_create(&th[i], NULL, run, &J[i]); }
    uint64_t words = 0;
    for (int i = 0; i < NTH; i++) { pthread_join(th[i], NULL); words += J[i].words; }
    return words;
}
static int cmp32(const void *a, const void *b) { uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b; return (x > y) - (x < y); }

static void tarjan(uint64_t n, uint64_t *off, uint32_t *adj) {
    int64_t *idx = malloc(n * 8), *low = malloc(n * 8);
    uint8_t *on = calloc(n, 1);
    uint32_t *st = malloc(n * 4), *cs = malloc(n * 4);
    uint64_t *ci = malloc(n * 8);
    for (uint64_t v = 0; v < n; v++) idx[v] = -1;
    int64_t counter = 0; uint64_t sp = 0, csp = 0; int32_t comp = 0;
    for (uint64_t s = 0; s < n; s++) {
        if (idx[s] >= 0) continue;
        cs[csp] = s; ci[csp] = off[s]; csp++;
        idx[s] = low[s] = counter++; st[sp++] = s; on[s] = 1;
        while (csp) {
            uint32_t v = cs[csp - 1];
            if (ci[csp - 1] < off[v + 1]) {
                uint32_t u = adj[ci[csp - 1]++];
                if (idx[u] < 0) { idx[u] = low[u] = counter++; st[sp++] = u; on[u] = 1; cs[csp] = u; ci[csp] = off[u]; csp++; }
                else if (on[u] && idx[u] < low[v]) low[v] = idx[u];
            } else {
                csp--;
                if (csp && low[v] < low[cs[csp - 1]]) low[cs[csp - 1]] = low[v];
                if (low[v] == idx[v]) {
                    uint64_t size = 0; uint32_t u; int self = 0;
                    for (uint64_t e = off[v]; e < off[v + 1]; e++) if (adj[e] == v) self = 1;
                    do { u = st[--sp]; on[u] = 0; scc[u] = comp; size++; } while (u != v);
                    if (size == 1 && !self) scc[v] = -1;
                    comp++;
                }
            }
        }
    }
    free(idx); free(low); free(on); free(st); free(cs); free(ci);
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: vper_shear A G TABLES DIR [THREADS]\n"); return 1; }
    A = atoi(argv[1]); G = atoi(argv[2]); NTH = argc > 5 ? atoi(argv[5]) : 10; if (NTH < 1) NTH = 1; if (NTH > MAXTH) NTH = MAXTH;
    R = A + 1; NC = 2 * R + 1;
    if (G < 2 || 4 * R * G > 32) { fprintf(stderr, "need G >= 2 and 4 (a+1) g <= 32\n"); return 1; }
    tab = malloc(1 << 18);
    FILE *f = fopen(argv[3], "rb");
    if (!f || fread(tab, 1, 1 << 18, f) != (1 << 18)) { fprintf(stderr, "tables\n"); return 1; }
    fclose(f);
    for (int lo = 0; lo < 64; lo++) for (int mi = 0; mi < 64; mi++) for (int hi = 0; hi < 64; hi++)
        okmid[lo | mi << 6][hi] = tab[code_of(lo, mi, hi)] & 1;
    nrow = 1 << (2 * NC);
    for (int h = 0; h < 64; h++) byhigh[h] = malloc(nrow * 4);
    for (int r = 0; r < nrow; r++) { int h = phigh(r); byhigh[h][nbyhigh[h]++] = r; }
    NKEY = 1ULL << (4 * R * G);
    pi = calloc(NKEY, 2);
    job *J = calloc(NTH, sizeof(job));
    for (int i = 0; i < NTH; i++) J[i].id = i;
    time_t t0 = time(NULL);
    uint64_t words = 0; int it;
    for (it = 1;; it++) {
        words = pass(J, 0);
        if (!changed) break;
        if (it > 20000) { fprintf(stderr, "no convergence\n"); return 2; }
    }
    int16_t mx = 0; for (uint64_t k = 0; k < NKEY; k++) if (pi[k] > mx) mx = pi[k];
    printf("vector %d(%d,1): %llu words; Bellman-Ford converged after %d passes (max potential %d): density <= 1/2\n",
           G, A, (unsigned long long)words, it, mx);
    fflush(stdout);
    pass(J, 1);
    uint64_t ne = 0; for (int i = 0; i < NTH; i++) ne += J[i].nb;
    uint32_t *TL = malloc(ne * 4), *TR = malloc(ne * 4); uint64_t q = 0;
    for (int i = 0; i < NTH; i++) { memcpy(TL + q, J[i].bL, J[i].nb * 4); memcpy(TR + q, J[i].bR, J[i].nb * 4); q += J[i].nb; free(J[i].bL); free(J[i].bR); }
    nodes = malloc(2 * ne * 4); memcpy(nodes, TL, ne * 4); memcpy(nodes + ne, TR, ne * 4);
    qsort(nodes, 2 * ne, 4, cmp32);
    nnodes = 0; for (uint64_t i = 0; i < 2 * ne; i++) if (!nnodes || nodes[nnodes - 1] != nodes[i]) nodes[nnodes++] = nodes[i];
    uint64_t *off = calloc(nnodes + 1, 8); uint32_t *adj = malloc(ne * 4), *src = malloc(ne * 4);
    for (uint64_t e = 0; e < ne; e++) { src[e] = find_node(TL[e]); off[src[e] + 1]++; }
    for (uint64_t v = 0; v < nnodes; v++) off[v + 1] += off[v];
    uint64_t *fill = malloc(nnodes * 8); memcpy(fill, off, nnodes * 8);
    for (uint64_t e = 0; e < ne; e++) adj[fill[src[e]]++] = find_node(TR[e]);
    free(fill); free(src); free(TL); free(TR);
    scc = malloc(nnodes * 4);
    tarjan(nnodes, off, adj);
    uint64_t oncyc = 0; for (uint64_t v = 0; v < nnodes; v++) oncyc += scc[v] >= 0;
    pass(J, 2);
    static uint8_t all[1 << 18];
    uint64_t ce = 0;
    for (int i = 0; i < NTH; i++) { ce += J[i].cnt; for (int c = 0; c < (1 << 18); c++) all[c] |= J[i].win[c]; }
    uint64_t nw = 0, ng = 0;
    for (int c = 0; c < (1 << 18); c++) { nw += all[c]; ng += all[c] && !(tab[c] & 2); }
    printf("tight edges %llu; tight graph %llu nodes, %llu on cycles; words on density-1/2 cycles %llu; "
           "window codes %llu (%llu not allowed) (%lds)\n", (unsigned long long)ne, (unsigned long long)nnodes,
           (unsigned long long)oncyc, (unsigned long long)ce, (unsigned long long)nw, (unsigned long long)ng,
           (long)(time(NULL) - t0));
    char path[4096];
    snprintf(path, sizeof path, "%s/cyc_windows_%d_%d.bin", argv[4], A, G);
    f = fopen(path, "wb"); fwrite(all, 1, 1 << 18, f); fclose(f);
    return 0;
}

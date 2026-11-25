/* Density-1/2 cycles of the vertical-period-p family, exactly, without an LP.

   A period-2 configuration invariant under (0, p) is a bi-infinite sequence of columns of p cells
   x 2 phases.  An edge is a cyclic 3 x p word (p rows of 6 bits, bit i + 3t = column i, phase t;
   every cyclic triple of consecutive rows an admissible 3x3 pair window), from its left two
   columns L to its right two columns R (4 bits per row: a0 b0 a1 b1), of integer weight
   w = (live cells of the middle column over both phases) - p.  Density <= 1/2 for the family is
   "no cycle of positive weight".  Bellman-Ford from pi = 0 (pi indexed by the 4p-bit key, p <= 8)
   either converges, giving pi(R) >= pi(L) + w on every edge, or keeps growing (a positive cycle).
   Every edge of a zero-weight cycle is tight (pi(R) = pi(L) + w), so the density-1/2 cycles are
   the cycles of the tight subgraph: its strongly connected components.  The program writes, for
   every 18-bit window code, whether it occurs on such a cycle (DIR/cyc_windows.bin, 2^18 bytes),
   and the words on those cycles (DIR/cyc_words.bin, P bytes each: the row codes).
   usage: vper_tight P TABLES DIR [THREADS]
     TABLES: 2^18 bytes by pair-window code (PAIR order of p2_family_core.py), bit 0 admissible. */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXTH 256                        /* most threads (per-thread arrays are static) */

static int P, NTH;
static uint8_t good[1 << 18];       /* by r0 | r1 << 6 | r2 << 12 */
static uint32_t code3[1 << 18];
static uint64_t *reach[17];         /* reach[m][u * 64 + (v >> 6)]: bit v, u -> v in m steps */
static int16_t *pi;                 /* 2^(4p) potentials */
static uint64_t NKEY;
static int phase;                   /* 0: relax, 1: count tight, 2: store tight, 3: windows */
static volatile int changed;

static uint32_t *TL, *TR;           /* tight edges */
static uint64_t ntight;
static uint32_t *nodes; static uint64_t nnodes;
static int32_t *scc;                /* by node index */
static uint8_t cyc_win[1 << 18];

static inline int reach_bit(int m, int u, int v) { return (reach[m][(uint64_t)u * 64 + (v >> 6)] >> (v & 63)) & 1; }
static inline uint32_t two(int r, int o) {
    return ((r >> o) & 1) | (((r >> (o + 1)) & 1) << 1) | (((r >> (3 + o)) & 1) << 2) | (((r >> (4 + o)) & 1) << 3);
}
static int64_t find_node(uint32_t k) {
    uint64_t lo = 0, hi = nnodes;
    while (lo < hi) { uint64_t m = (lo + hi) / 2; if (nodes[m] < k) lo = m + 1; else hi = m; }
    return (lo < nnodes && nodes[lo] == k) ? (int64_t)lo : -1;
}

typedef struct { int id; uint64_t words, cnt; uint32_t *bufL, *bufR; uint64_t nb, cap; uint8_t win[1 << 18];
                 uint8_t *cw; uint64_t ncw, capw; } job;

static void leaf(job *J, const int *w) {
    uint32_t L = 0, R = 0; int live = 0;
    for (int j = 0; j < P; j++) {
        L |= two(w[j], 0) << (4 * j);
        R |= two(w[j], 1) << (4 * j);
        live += ((w[j] >> 1) & 1) + ((w[j] >> 4) & 1);
    }
    int wt = live - P;
    J->words++;
    if (phase == 0) {
        int v = pi[L] + wt;
        int16_t cur = __atomic_load_n(&pi[R], __ATOMIC_RELAXED);
        while (v > cur) {
            if (v > 32000) { fprintf(stderr, "potential overflow: positive cycle (density > 1/2)\n"); exit(2); }
            if (__atomic_compare_exchange_n(&pi[R], &cur, (int16_t)v, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
                changed = 1; break;
            }
        }
        return;
    }
    if (pi[R] != pi[L] + wt) return;
    if (phase == 1) { J->cnt++; return; }
    if (phase == 2) {
        if (J->nb == J->cap) {
            J->cap = J->cap ? 2 * J->cap : 1 << 16;
            J->bufL = realloc(J->bufL, J->cap * 4); J->bufR = realloc(J->bufR, J->cap * 4);
        }
        J->bufL[J->nb] = L; J->bufR[J->nb] = R; J->nb++;
        return;
    }
    int64_t a = find_node(L), b = find_node(R);
    if (a < 0 || b < 0 || scc[a] != scc[b] || scc[a] < 0) return;
    J->cnt++;
    for (int j = 0; j < P; j++) {
        int s = w[(j + P - 1) % P] | w[j] << 6 | w[(j + 1) % P] << 12;
        J->win[code3[s] & 0x3ffff] = 1;
    }
    if (J->ncw == J->capw) { J->capw = J->capw ? 2 * J->capw : 1024; J->cw = realloc(J->cw, J->capw * P); }
    for (int j = 0; j < P; j++) J->cw[J->ncw * P + j] = (uint8_t)w[j];
    J->ncw++;
}

static void dfs(job *J, int *w, int d) {
    if (d == P) {
        if (!good[w[P - 2] | w[P - 1] << 6 | w[0] << 12] || !good[w[P - 1] | w[0] << 6 | w[1] << 12]) return;
        leaf(J, w);
        return;
    }
    int base = w[d - 2] | w[d - 1] << 6;
    int start = w[0] * 64 + w[1];
    for (int r = 0; r < 64; r++) {
        if (!good[base | r << 12]) continue;
        /* the pair (w[d-1], r) must return to the start pair (w[0], w[1]) in P - d + 1 steps */
        if (!reach_bit(P - d + 1, w[d - 1] * 64 + r, start)) continue;
        w[d] = r;
        dfs(J, w, d + 1);
    }
}

static void *run(void *arg) {
    job *J = arg;
    int w[32];
    for (int s = J->id; s < 4096; s += NTH) {        /* pairs are indexed x * 64 + y, x the lower row */
        w[0] = s >> 6; w[1] = s & 63;
        if (!reach_bit(P, s, s)) continue;
        dfs(J, w, 2);
    }
    return NULL;
}

static uint64_t pass(job *J, int ph) {
    phase = ph; changed = 0;
    pthread_t th[MAXTH];
    for (int i = 0; i < NTH; i++) { J[i].words = 0; J[i].cnt = 0; pthread_create(&th[i], NULL, run, &J[i]); }
    uint64_t words = 0;
    for (int i = 0; i < NTH; i++) { pthread_join(th[i], NULL); words += J[i].words; }
    return words;
}

static int cmp32(const void *a, const void *b) { uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b; return (x > y) - (x < y); }

/* iterative Tarjan on CSR (off, adj) over n nodes; scc[v] = component id, -1 for trivial ones without a self-loop */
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
                if (idx[u] < 0) {
                    idx[u] = low[u] = counter++; st[sp++] = u; on[u] = 1;
                    cs[csp] = u; ci[csp] = off[u]; csp++;
                } else if (on[u] && idx[u] < low[v]) low[v] = idx[u];
            } else {
                csp--;
                if (csp && low[v] < low[cs[csp - 1]]) low[cs[csp - 1]] = low[v];
                if (low[v] == idx[v]) {
                    uint64_t size = 0; uint32_t u;
                    int self = 0;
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
    if (argc < 4) { fprintf(stderr, "usage: vper_tight P TABLES DIR [THREADS]\n"); return 1; }
    P = atoi(argv[1]); NTH = argc > 4 ? atoi(argv[4]) : 10; if (NTH < 1) NTH = 1; if (NTH > MAXTH) NTH = MAXTH;
    if (P < 3 || P > 8) { fprintf(stderr, "P must be 3..8\n"); return 1; }
    uint8_t *tab = malloc(1 << 18);
    FILE *f = fopen(argv[2], "rb");
    if (!f || fread(tab, 1, 1 << 18, f) != (1 << 18)) { fprintf(stderr, "tables\n"); return 1; }
    fclose(f);
    for (int s = 0; s < (1 << 18); s++) {
        int rs[3] = {s & 63, (s >> 6) & 63, s >> 12};
        uint32_t c = 0;
        for (int jj = 0; jj < 3; jj++)
            for (int t = 0; t < 2; t++)
                for (int i = 0; i < 3; i++)
                    c |= (uint32_t)((rs[jj] >> (i + 3 * t)) & 1) << (t * 9 + 3 * jj + i);
        code3[s] = c;
        good[s] = tab[c] & 1;
    }
    /* reach[m]: pairs (a,b) -> (c,d) in m steps; reach[0] = identity */
    for (int m = 0; m <= P; m++) reach[m] = calloc(4096 * 64, 8);
    for (int u = 0; u < 4096; u++) reach[0][(uint64_t)u * 64 + (u >> 6)] |= 1ULL << (u & 63);
    /* pairs are indexed x * 64 + y (x the earlier row); one step (x, y) -> (y, z) when good[x | y << 6 | z << 12] */
    for (int m = 1; m <= P; m++)
        for (int x = 0; x < 64; x++)
            for (int y = 0; y < 64; y++) {
                uint64_t *dst = &reach[m][(uint64_t)(x * 64 + y) * 64];
                for (int z = 0; z < 64; z++) {
                    if (!good[x | y << 6 | z << 12]) continue;
                    uint64_t *src = &reach[m - 1][(uint64_t)(y * 64 + z) * 64];
                    for (int k = 0; k < 64; k++) dst[k] |= src[k];
                }
            }
    NKEY = 1ULL << (4 * P);
    pi = calloc(NKEY, 2);
    if (!pi) { fprintf(stderr, "alloc pi\n"); return 1; }
    job *J = calloc(NTH, sizeof(job));
    for (int i = 0; i < NTH; i++) J[i].id = i;
    time_t t0 = time(NULL);
    uint64_t words = 0;
    int it;
    for (it = 1; ; it++) {
        words = pass(J, 0);
        if (it == 1 || it % 10 == 0) { fprintf(stderr, "pass %d: %llu words (%lds)\n", it, (unsigned long long)words, (long)(time(NULL) - t0)); }
        if (!changed) break;
        if (it > 20000) { fprintf(stderr, "no convergence: positive cycle?\n"); return 2; }
    }
    int16_t mx = 0; for (uint64_t k = 0; k < NKEY; k++) if (pi[k] > mx) mx = pi[k];
    if (P <= 7) {                                     /* small p: write the potentials */
        char pp[4096]; snprintf(pp, sizeof pp, "%s/pi_%d.bin", argv[3], P);
        FILE *g = fopen(pp, "wb"); fwrite(pi, 2, NKEY, g); fclose(g);
    }
    printf("vertical period %d: %llu words; Bellman-Ford converged after %d passes (max potential %d): "
           "density <= 1/2\n", P, (unsigned long long)words, it, mx);
    pass(J, 1);
    uint64_t nt = 0; for (int i = 0; i < NTH; i++) nt += J[i].cnt;
    printf("tight edges: %llu\n", (unsigned long long)nt);
    fflush(stdout);
    pass(J, 2);
    ntight = 0; for (int i = 0; i < NTH; i++) ntight += J[i].nb;
    TL = malloc(ntight * 4); TR = malloc(ntight * 4);
    uint64_t q = 0;
    for (int i = 0; i < NTH; i++) {
        memcpy(TL + q, J[i].bufL, J[i].nb * 4); memcpy(TR + q, J[i].bufR, J[i].nb * 4);
        q += J[i].nb; free(J[i].bufL); free(J[i].bufR);
    }
    nodes = malloc(2 * ntight * 4);
    memcpy(nodes, TL, ntight * 4); memcpy(nodes + ntight, TR, ntight * 4);
    qsort(nodes, 2 * ntight, 4, cmp32);
    nnodes = 0;
    for (uint64_t i = 0; i < 2 * ntight; i++) if (!nnodes || nodes[nnodes - 1] != nodes[i]) nodes[nnodes++] = nodes[i];
    uint64_t *off = calloc(nnodes + 1, 8);
    uint32_t *adj = malloc(ntight * 4);
    uint32_t *src = malloc(ntight * 4);
    for (uint64_t e = 0; e < ntight; e++) { src[e] = find_node(TL[e]); off[src[e] + 1]++; }
    for (uint64_t v = 0; v < nnodes; v++) off[v + 1] += off[v];
    uint64_t *fill = malloc(nnodes * 8); memcpy(fill, off, nnodes * 8);
    for (uint64_t e = 0; e < ntight; e++) adj[fill[src[e]]++] = find_node(TR[e]);
    free(fill); free(src); free(TL); free(TR);
    scc = malloc(nnodes * 4);
    tarjan(nnodes, off, adj);
    uint64_t oncyc = 0; for (uint64_t v = 0; v < nnodes; v++) oncyc += scc[v] >= 0;
    printf("tight graph: %llu nodes, %llu on cycles\n", (unsigned long long)nnodes, (unsigned long long)oncyc);
    pass(J, 3);
    uint64_t ce = 0;
    for (int i = 0; i < NTH; i++) { ce += J[i].cnt; for (int c = 0; c < (1 << 18); c++) cyc_win[c] |= J[i].win[c]; }
    uint64_t nw = 0, nglue = 0;
    for (int c = 0; c < (1 << 18); c++) { nw += cyc_win[c]; nglue += cyc_win[c] && !(tab[c] & 2); }
    printf("words on density-1/2 cycles: %llu; window codes on them: %llu (%llu not allowed) (%lds)\n",
           (unsigned long long)ce, (unsigned long long)nw, (unsigned long long)nglue, (long)(time(NULL) - t0));
    char path[4096];
    snprintf(path, sizeof path, "%s/cyc_windows.bin", argv[3]);
    f = fopen(path, "wb"); fwrite(cyc_win, 1, 1 << 18, f); fclose(f);
    snprintf(path, sizeof path, "%s/cyc_words.bin", argv[3]);
    f = fopen(path, "wb");
    for (int i = 0; i < NTH; i++) fwrite(J[i].cw, P, J[i].ncw, f);
    fclose(f);
    return 0;
}

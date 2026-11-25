/* Closure test for a translation family: the window codes on density-1/2 cycles.

   The family of a primitive (a, b) (fam_core.c): a state is 2r cells of both phase words (r = |a|
   + |b|), an edge appends one cell and is valid when Life holds at the centre in both phases and
   both 3x3 pair windows at the centre are admissible; the edge carries the centre cell, weight
   w = (live cell-phases at the centre) - 1, and its two pair windows (x, F x), (F x, x).  On the
   core (states on bi-infinite walks, from fam_core / fam_core_dfs) Bellman-Ford from pi = 0
   either converges (density <= 1/2 in the family) or diverges (a positive cycle).  Every edge of a
   zero-weight cycle is tight (pi(v) = pi(u) + w), so the density-1/2 cycles are the cycles of the
   tight subgraph; the program marks every window code on them (OUT, 2^18 bytes) and reports how
   many are not allowed (TABLES bit 1).  No kappa, no LP: this is all the closure needs.
   usage: fam_tight A B CORE TABLES OUT [THREADS [CYCLES]]
     CORE: sorted uint64 states; TABLES: 2^18 bytes, bit 0 admissible, bit 1 allowed;
     CYCLES: optional output, the tight edges inside cyclic components as uint64 state pairs. */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXTH 256                        /* most threads (per-thread arrays are static) */

static int R, NB, NTH;
static int off[8], wpos[9];
static uint8_t *tab;
static uint64_t mask, *S, nS;
static int16_t *pi;
static volatile int changed;
static int phase;
static int32_t *scc;
static uint8_t win[MAXTH][1 << 18];
static uint64_t *TU[MAXTH], *TV[MAXTH], nT[MAXTH], capT[MAXTH];   /* tight edges (state indices) */
static uint64_t oncyc[MAXTH];

static inline int nextc(uint64_t W, int c) {
    int cnt = 0;
    for (int k = 0; k < 8; k++) cnt += (W >> (R + off[k])) & 1;
    return c ? (cnt == 2 || cnt == 3) : cnt == 3;
}
static inline int edge(uint64_t U, uint64_t V, uint32_t *pa, uint32_t *pb) {
    int cu = (U >> R) & 1, cv = (V >> R) & 1;
    if (nextc(U, cu) != cv || nextc(V, cv) != cu) return 0;
    uint32_t a = 0, b = 0;
    for (int n = 0; n < 9; n++) {
        uint32_t bu = (U >> (R + wpos[n])) & 1, bv = (V >> (R + wpos[n])) & 1;
        a |= bu << n | bv << (n + 9);
        b |= bv << n | bu << (n + 9);
    }
    *pa = a; *pb = b;
    return (tab[a] & 1) && (tab[b] & 1);
}
static inline int64_t find(uint64_t s) {
    uint64_t lo = 0, hi = nS;
    while (lo < hi) { uint64_t m = (lo + hi) / 2; if (S[m] < s) lo = m + 1; else hi = m; }
    return (lo < nS && S[lo] == s) ? (int64_t)lo : -1;
}

static void *work(void *arg) {
    int id = (int)(intptr_t)arg;
    for (uint64_t i = id; i < nS; i += NTH) {
        uint64_t Us = S[i] & mask, Vs = S[i] >> NB;
        for (int c = 0; c < 4; c++) {
            uint64_t U = Us | ((uint64_t)(c & 1) << NB), V = Vs | ((uint64_t)(c >> 1) << NB);
            uint32_t pa, pb;
            if (!edge(U, V, &pa, &pb)) continue;
            int64_t j = find((U >> 1) | ((V >> 1) << NB));
            if (j < 0) continue;
            int w = (int)((U >> R) & 1) + (int)((V >> R) & 1) - 1;
            if (phase == 0) {
                int v = __atomic_load_n(&pi[i], __ATOMIC_RELAXED) + w;
                int16_t cur = __atomic_load_n(&pi[j], __ATOMIC_RELAXED);
                while (v > cur) {
                    if (v > 32000) { fprintf(stderr, "positive cycle: density above 1/2\n"); exit(2); }
                    if (__atomic_compare_exchange_n(&pi[j], &cur, (int16_t)v, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
                        changed = 1; break;
                    }
                }
            } else if (pi[j] == pi[i] + w) {
                if (phase == 1) {
                    if (nT[id] == capT[id]) {
                        capT[id] = capT[id] ? 2 * capT[id] : 1 << 16;
                        TU[id] = realloc(TU[id], capT[id] * 8); TV[id] = realloc(TV[id], capT[id] * 8);
                    }
                    TU[id][nT[id]] = i; TV[id][nT[id]] = j; nT[id]++;
                } else if (scc[i] >= 0 && scc[i] == scc[j]) {
                    win[id][pa] = 1; win[id][pb] = 1; oncyc[id]++;
                }
            }
        }
    }
    return NULL;
}

static void run(int ph) {
    phase = ph; changed = 0;
    pthread_t th[MAXTH];
    for (int t = 0; t < NTH; t++) pthread_create(&th[t], NULL, work, (void *)(intptr_t)t);
    for (int t = 0; t < NTH; t++) pthread_join(th[t], NULL);
}

static void tarjan(uint64_t n, uint64_t *off_, uint64_t *adj) {
    int64_t *idx = malloc(n * 8), *low = malloc(n * 8);
    uint8_t *on = calloc(n, 1);
    uint64_t *st = malloc(n * 8), *cs = malloc(n * 8), *ci = malloc(n * 8);
    for (uint64_t v = 0; v < n; v++) { idx[v] = -1; scc[v] = -1; }
    int64_t counter = 0; uint64_t sp = 0, csp = 0; int32_t comp = 0;
    for (uint64_t s = 0; s < n; s++) {
        if (idx[s] >= 0 || off_[s] == off_[s + 1]) continue;
        cs[csp] = s; ci[csp] = off_[s]; csp++;
        idx[s] = low[s] = counter++; st[sp++] = s; on[s] = 1;
        while (csp) {
            uint64_t v = cs[csp - 1];
            if (ci[csp - 1] < off_[v + 1]) {
                uint64_t u = adj[ci[csp - 1]++];
                if (idx[u] < 0) { idx[u] = low[u] = counter++; st[sp++] = u; on[u] = 1; cs[csp] = u; ci[csp] = off_[u]; csp++; }
                else if (on[u] && idx[u] < low[v]) low[v] = idx[u];
            } else {
                csp--;
                if (csp && low[v] < low[cs[csp - 1]]) low[cs[csp - 1]] = low[v];
                if (low[v] == idx[v]) {
                    uint64_t size = 0, u; int self = 0;
                    for (uint64_t e = off_[v]; e < off_[v + 1]; e++) if (adj[e] == v) self = 1;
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
    if (argc < 6) { fprintf(stderr, "usage: fam_tight A B CORE TABLES OUT [THREADS]\n"); return 1; }
    int a = atoi(argv[1]), b = atoi(argv[2]);
    NTH = argc > 6 ? atoi(argv[6]) : 8; if (NTH < 1) NTH = 1; if (NTH > MAXTH) NTH = MAXTH;
    R = abs(a) + abs(b); NB = 2 * R; mask = (1ULL << NB) - 1;
    int k = 0;
    for (int di = -1; di <= 1; di++)
        for (int dj = -1; dj <= 1; dj++)
            if (di || dj) off[k++] = b * di - a * dj;
    for (int j = -1; j <= 1; j++)
        for (int i = -1; i <= 1; i++) wpos[(j + 1) * 3 + (i + 1)] = b * i - a * j;
    FILE *f = fopen(argv[3], "rb");
    if (!f) { perror(argv[3]); return 1; }
    fseek(f, 0, SEEK_END); nS = ftell(f) / 8; fseek(f, 0, SEEK_SET);
    S = malloc(nS * 8);
    if (fread(S, 8, nS, f) != nS) { fprintf(stderr, "short core\n"); return 1; }
    fclose(f);
    tab = malloc(1 << 18);
    f = fopen(argv[4], "rb");
    if (!f || fread(tab, 1, 1 << 18, f) != (1 << 18)) { fprintf(stderr, "tables\n"); return 1; }
    fclose(f);
    pi = calloc(nS, 2);
    time_t t0 = time(NULL);
    int it;
    for (it = 1;; it++) {
        run(0);
        if (!changed) break;
        if (it > 100000) { fprintf(stderr, "no convergence\n"); return 2; }
    }
    int16_t mx = 0; for (uint64_t i = 0; i < nS; i++) if (pi[i] > mx) mx = pi[i];
    run(1);
    uint64_t ne = 0; for (int t = 0; t < NTH; t++) ne += nT[t];
    uint64_t *off_ = calloc(nS + 1, 8), *adj = malloc(ne * 8);
    for (int t = 0; t < NTH; t++) for (uint64_t e = 0; e < nT[t]; e++) off_[TU[t][e] + 1]++;
    for (uint64_t v = 0; v < nS; v++) off_[v + 1] += off_[v];
    uint64_t *fill = malloc(nS * 8); memcpy(fill, off_, nS * 8);
    for (int t = 0; t < NTH; t++) { for (uint64_t e = 0; e < nT[t]; e++) adj[fill[TU[t][e]]++] = TV[t][e]; free(TU[t]); free(TV[t]); }
    free(fill);
    scc = malloc(nS * 4);
    tarjan(nS, off_, adj);
    uint64_t nc = 0; for (uint64_t v = 0; v < nS; v++) nc += scc[v] >= 0;
    run(2);
    static uint8_t all[1 << 18];
    uint64_t ce = 0;
    for (int t = 0; t < NTH; t++) { ce += oncyc[t]; for (int c = 0; c < (1 << 18); c++) all[c] |= win[t][c]; }
    uint64_t nw = 0, ng = 0;
    for (int c = 0; c < (1 << 18); c++) { nw += all[c]; ng += all[c] && !(tab[c] & 2); }
    printf("family (%d,%d): %llu core states; Bellman-Ford converged after %d passes (max potential %d): "
           "density <= 1/2; %llu tight edges, %llu states on density-1/2 cycles, %llu edges on them; "
           "%llu window codes (%llu not allowed) (%lds)\n", a, b, (unsigned long long)nS, it, mx,
           (unsigned long long)ne, (unsigned long long)nc, (unsigned long long)ce, (unsigned long long)nw,
           (unsigned long long)ng, (long)(time(NULL) - t0));
    f = fopen(argv[5], "wb"); fwrite(all, 1, 1 << 18, f); fclose(f);
    if (argc > 7) {
        f = fopen(argv[7], "wb");
        for (uint64_t v = 0; v < nS; v++)
            if (scc[v] >= 0)
                for (uint64_t e = off_[v]; e < off_[v + 1]; e++)
                    if (scc[adj[e]] == scc[v]) { uint64_t pr[2] = {S[v], S[adj[e]]}; fwrite(pr, 8, 2, f); }
        fclose(f);
    }
    return 0;
}

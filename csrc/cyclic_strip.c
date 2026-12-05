/* Horizontally periodic configurations of period p on a window set (compute roadmap M.3, 2026-12-05).

   States are row pairs (rows i-1, i) of cyclic length p (p <= 6), as p row-pair letters of 4 bits
   (bit r + 2t, letter j at bits 4j..4j+3).  u -> u' is valid when every cyclic window (columns
   j-1, j, j+1 mod p) of the 3-row band lies in WL; the weight is the excess of row i (stator +1,
   dead -1).  A doubly periodic configuration of horizontal period p is a cycle; density 1/2 means
   mean weight 0.  The program trims to the core, runs integer Bellman-Ford at mean 0 (it must
   converge if no period-p configuration has density above 1/2), and writes the row triples of the
   edges that lie on zero-weight cycles (tight edges inside strongly connected components of the
   tight graph): these are the row triples of the period-p density-1/2 configurations.
   output: lines "u u2" (the two row-pair codes of each tight edge).
   usage: cyclic_strip WLFILE P OUT */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t WL[1 << 18];
static int P; static uint64_t N;
static int COL[16][4], BOT[64], CHI[16];
static uint8_t *live;
static int64_t *h;

static int weight(uint64_t u) { int s = 0; for (int j = 0; j < P; j++) s += CHI[(u >> (4 * j)) & 15]; return s; }

/* enumerate successors of u: callback */
typedef void (*cb_t)(uint64_t u, uint64_t v, void *ctx);
static int top_[8], d_[8];
static void rec(int j, uint64_t v, uint64_t u, cb_t cb, void *ctx) {
    if (j == P) {
        /* close the cycle: windows at columns P-1 (d[P-2], d[P-1], d[0]) and 0 (d[P-1], d[0], d[1]) */
        if (!WL[(d_[P - 2] << 12) | (d_[P - 1] << 6) | d_[0]]) return;
        if (!WL[(d_[P - 1] << 12) | (d_[0] << 6) | d_[1]]) return;
        cb(u, v, ctx);
        return;
    }
    for (int x = 0; x < 4; x++) {
        int d = COL[top_[j]][x];
        d_[j] = d;
        if (j >= 2 && !WL[(d_[j - 2] << 12) | (d_[j - 1] << 6) | d]) continue;
        rec(j + 1, v | ((uint64_t)BOT[d] << (4 * j)), u, cb, ctx);
    }
}
static void succ(uint64_t u, cb_t cb, void *ctx) {
    for (int j = 0; j < P; j++) top_[j] = (u >> (4 * j)) & 15;
    rec(0, 0, u, cb, ctx);
}

static int found; static void cb_any(uint64_t u, uint64_t v, void *c) { (void)u; (void)c; if (live[v]) found = 1; }
static int64_t changes;
static void cb_relax(uint64_t u, uint64_t v, void *c) {
    (void)c;
    if (!live[v]) return;
    int64_t cand = h[u] + weight(u);
    if (cand > h[v]) { h[v] = cand; changes++; }
}
static FILE *OUTF; static uint8_t *ontight; static int32_t *comp;
static void cb_tight(uint64_t u, uint64_t v, void *c) {
    (void)c;
    if (!live[v]) return;
    if (h[v] == h[u] + weight(u) && comp[u] >= 0 && comp[u] == comp[v]) fprintf(OUTF, "%llu %llu\n",
        (unsigned long long)u, (unsigned long long)v);
}

/* tight graph adjacency for SCC (Tarjan, iterative) */
static uint64_t *tadj; static uint64_t *toff; static uint64_t tcnt;
static void cb_count(uint64_t u, uint64_t v, void *c) { (void)c; if (live[v] && h[v] == h[u] + weight(u)) toff[u + 1]++; }
static void cb_fill(uint64_t u, uint64_t v, void *c) {
    (void)c; uint64_t *pos = c ? c : NULL; (void)pos;
    if (live[v] && h[v] == h[u] + weight(u)) tadj[tcnt++] = v;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: cyclic_strip WL P OUT\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(WL, 1, sizeof WL, f) != sizeof WL) { fprintf(stderr, "bad WL\n"); return 2; }
    fclose(f);
    P = atoi(argv[2]); N = 1ULL << (4 * P);
    for (int p = 0; p < 16; p++) {
        for (int x = 0; x < 4; x++)
            COL[p][x] = (p & 1) | (p & 2) | ((x & 1) << 2) | (((p >> 2) & 1) << 3) | (((p >> 3) & 1) << 4) | (((x >> 1) & 1) << 5);
        int a = (p >> 1) & 1, b = (p >> 3) & 1;
        CHI[p] = (a && b) ? 1 : (!a && !b) ? -1 : 0;
    }
    for (int d = 0; d < 64; d++)
        BOT[d] = ((d >> 1) & 1) | (((d >> 2) & 1) << 1) | (((d >> 4) & 1) << 2) | (((d >> 5) & 1) << 3);
    live = malloc(N); memset(live, 1, N);
    uint8_t *nl = malloc(N);
    /* trimming: a live successor and (by vertical flip symmetry of WL) a live successor of the flip */
    for (int it = 0;; it++) {
        uint64_t cnt = 0;
        for (uint64_t u = 0; u < N; u++) {
            nl[u] = 0;
            if (!live[u]) continue;
            found = 0; succ(u, cb_any, NULL);
            if (!found) continue;
            uint64_t fu = 0;
            for (int j = 0; j < P; j++) {
                int p = (u >> (4 * j)) & 15;
                int q = ((p & 1) << 1) | ((p >> 1) & 1) | ((p & 4) << 1) | ((p >> 1) & 4);
                fu |= (uint64_t)q << (4 * j);
            }
            found = 0; succ(fu, cb_any, NULL);
            if (found) { nl[u] = 1; cnt++; }
        }
        int same = !memcmp(nl, live, N);
        memcpy(live, nl, N);
        fprintf(stderr, "trim %d: %llu\n", it, (unsigned long long)cnt);
        if (same) break;
    }
    h = calloc(N, 8);
    int conv = 0;
    for (int sw = 0; sw < 100000; sw++) {
        changes = 0;
        for (uint64_t u = 0; u < N; u++) if (live[u]) succ(u, cb_relax, NULL);
        if (!changes) { conv = 1; fprintf(stderr, "Bellman-Ford converged after %d sweeps\n", sw); break; }
    }
    if (!conv) { printf("positive cycle: some period-%d configuration has density above 1/2\n", P); return 1; }
    /* strongly connected components of the tight graph */
    toff = calloc(N + 1, 8);
    for (uint64_t u = 0; u < N; u++) if (live[u]) succ(u, cb_count, NULL);
    for (uint64_t u = 0; u < N; u++) toff[u + 1] += toff[u];
    tadj = malloc(8 * (toff[N] + 1)); tcnt = 0;
    for (uint64_t u = 0; u < N; u++) { if (live[u]) succ(u, cb_fill, NULL); }
    comp = malloc(4 * N); for (uint64_t u = 0; u < N; u++) comp[u] = -1;
    int64_t *idx = malloc(8 * N), *low = malloc(8 * N); uint8_t *onst = calloc(N, 1);
    for (uint64_t u = 0; u < N; u++) idx[u] = -1;
    uint64_t *stk = malloc(8 * N), sp = 0, *cs = malloc(8 * N), *ci = malloc(8 * N), csp = 0;
    int64_t counter = 0; int32_t ncomp = 0;
    for (uint64_t r = 0; r < N; r++) {
        if (!live[r] || idx[r] >= 0) continue;
        cs[csp] = r; ci[csp] = toff[r]; csp++; idx[r] = low[r] = counter++; stk[sp++] = r; onst[r] = 1;
        while (csp) {
            uint64_t v = cs[csp - 1];
            if (ci[csp - 1] < toff[v + 1]) {
                uint64_t w = tadj[ci[csp - 1]++];
                if (idx[w] < 0) { idx[w] = low[w] = counter++; stk[sp++] = w; onst[w] = 1; cs[csp] = w; ci[csp] = toff[w]; csp++; }
                else if (onst[w] && idx[w] < low[v]) low[v] = idx[w];
            } else {
                if (low[v] == idx[v]) {
                    uint64_t w, size = 0, start = sp;
                    do { w = stk[--sp]; onst[w] = 0; size++; } while (w != v);
                    int keep = size > 1;
                    if (!keep) { for (uint64_t i = toff[v]; i < toff[v + 1]; i++) if (tadj[i] == v) keep = 1; }
                    for (uint64_t i = sp; i < start; i++) comp[stk[i]] = keep ? ncomp : -1;
                    if (keep) ncomp++;
                }
                csp--;
                if (csp) { uint64_t p2 = cs[csp - 1]; if (low[v] < low[p2]) low[p2] = low[v]; }
            }
        }
    }
    OUTF = fopen(argv[3], "w");
    for (uint64_t u = 0; u < N; u++) if (live[u] && comp[u] >= 0) succ(u, cb_tight, NULL);
    fclose(OUTF);
    printf("period %d: core states counted; %d strongly connected tight components\n", P, ncomp);
    return 0;
}

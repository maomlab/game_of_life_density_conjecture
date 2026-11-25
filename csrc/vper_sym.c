/* vper_tight.c for larger vertical periods: potentials on symmetry classes of keys.

   Same problem as vper_tight.c (cyclic 3 x p words as edges L -> R between two-column strips,
   weight = live cells of the middle column over both phases - p; density <= 1/2 iff no positive
   cycle; density-1/2 cycles = cycles of the tight subgraph).  The graph is invariant under the
   vertical rotations, the phase swap and the up-down flip (order 4p), all of which keep the
   direction of the edges, so the Bellman-Ford potentials from pi = 0 are invariant and are stored
   once per class of keys (canonical key = the least image), in a lock-free hash table.  The tight
   subgraph is built on the classes (edges (class L, class R), kept for words whose L is canonical,
   which meets every orbit of edges); a closed walk of the quotient lifts to a closed walk of the
   graph (repeat it until the group element closes up), so the words on density-1/2 cycles are the
   tight words whose two classes lie in one strongly connected component of the quotient.
   Output as vper_tight.c: DIR/cyc_windows.bin, DIR/cyc_words.bin.
   With GOL_DENSITY_DEADLINE set (deadline.h) the tool stops before a pass that would not finish in
   time, writes DIR/vper_sym.ckpt (hash table, potentials, passes done) and exits with code 3; the
   same command resumes from it.
   usage: vper_sym P TABLES DIR [THREADS] [HASHBITS]   (P <= 10) */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "deadline.h"

#define MAXTH 256                        /* most threads (per-thread arrays are static) */

static int P, NTH;
static uint8_t good[1 << 18];
static uint32_t code3[1 << 18];
static uint64_t *reach[17];
static uint64_t KMASK, SWAPM;
static uint64_t *hk; static int16_t *hv; static uint64_t HMASK;
static int phase; static volatile int changed;
static uint64_t *nodes; static uint64_t nnodes; static int32_t *scc;
static uint8_t cyc_win[1 << 18];

static inline int reach_bit(int m, int u, int v) { return (reach[m][(uint64_t)u * 64 + (v >> 6)] >> (v & 63)) & 1; }
static inline uint64_t two(int r, int o) {
    return ((r >> o) & 1) | (((r >> (o + 1)) & 1) << 1) | (((r >> (3 + o)) & 1) << 2) | (((r >> (4 + o)) & 1) << 3);
}
static inline uint64_t rotk(uint64_t k, int t) { return t ? ((k << (4 * t)) | (k >> (4 * (P - t)))) & KMASK : k; }
static inline uint64_t flipk(uint64_t k) {
    uint64_t o = 0;
    for (int j = 0; j < P; j++) o |= ((k >> (4 * j)) & 15) << (4 * (P - 1 - j));
    return o;
}
static inline uint64_t canon(uint64_t k) {
    uint64_t s = ((k & SWAPM) << 2) | ((k >> 2) & SWAPM);
    uint64_t c[4] = {k, s, flipk(k), flipk(s)}, best = UINT64_MAX;
    for (int a = 0; a < 4; a++)
        for (int t = 0; t < P; t++) { uint64_t v = rotk(c[a], t); if (v < best) best = v; }
    return best;
}
static inline uint64_t mix(uint64_t x) {
    x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x;
}
static uint64_t slot(uint64_t key) {            /* find or insert */
    uint64_t i = mix(key) & HMASK;
    for (;;) {
        uint64_t cur = __atomic_load_n(&hk[i], __ATOMIC_ACQUIRE);
        if (cur == key) return i;
        if (cur == UINT64_MAX) {
            uint64_t exp = UINT64_MAX;
            if (__atomic_compare_exchange_n(&hk[i], &exp, key, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) return i;
            if (exp == key) return i;
        }
        i = (i + 1) & HMASK;
    }
}
static int64_t find_node(uint64_t k) {
    uint64_t lo = 0, hi = nnodes;
    while (lo < hi) { uint64_t m = (lo + hi) / 2; if (nodes[m] < k) lo = m + 1; else hi = m; }
    return (lo < nnodes && nodes[lo] == k) ? (int64_t)lo : -1;
}

typedef struct { int id; uint64_t words, cnt; uint64_t *bL, *bR; uint64_t nb, cap; uint8_t win[1 << 18];
                 uint8_t *cw; uint64_t ncw, capw; } job;

static void leaf(job *J, const int *w) {
    uint64_t L = 0, R = 0; int live = 0;
    for (int j = 0; j < P; j++) {
        L |= two(w[j], 0) << (4 * j);
        R |= two(w[j], 1) << (4 * j);
        live += ((w[j] >> 1) & 1) + ((w[j] >> 4) & 1);
    }
    int wt = live - P;
    uint64_t cL = canon(L), cR = canon(R);
    uint64_t sL = slot(cL), sR = slot(cR);
    J->words++;
    if (phase == 0) {
        int v = __atomic_load_n(&hv[sL], __ATOMIC_RELAXED) + wt;
        int16_t cur = __atomic_load_n(&hv[sR], __ATOMIC_RELAXED);
        while (v > cur) {
            if (v > 32000) { fprintf(stderr, "potential overflow: positive cycle (density > 1/2)\n"); exit(2); }
            if (__atomic_compare_exchange_n(&hv[sR], &cur, (int16_t)v, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) { changed = 1; break; }
        }
        return;
    }
    if (hv[sR] != hv[sL] + wt) return;
    if (phase == 1) { J->cnt++; return; }
    if (phase == 2) {
        if (L != cL) return;
        if (J->nb == J->cap) { J->cap = J->cap ? 2 * J->cap : 1 << 16; J->bL = realloc(J->bL, J->cap * 8); J->bR = realloc(J->bR, J->cap * 8); }
        J->bL[J->nb] = cL; J->bR[J->nb] = cR; J->nb++;
        return;
    }
    int64_t a = find_node(cL), b = find_node(cR);
    if (a < 0 || b < 0 || scc[a] < 0 || scc[a] != scc[b]) return;
    J->cnt++;
    for (int j = 0; j < P; j++) {
        int s = w[(j + P - 1) % P] | w[j] << 6 | w[(j + 1) % P] << 12;
        J->win[code3[s]] = 1;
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
    int base = w[d - 2] | w[d - 1] << 6, start = w[0] * 64 + w[1];
    for (int r = 0; r < 64; r++) {
        if (!good[base | r << 12] || !reach_bit(P - d + 1, w[d - 1] * 64 + r, start)) continue;
        w[d] = r;
        dfs(J, w, d + 1);
    }
}

static uint64_t next_item;           /* work items: (start pair, third row), taken dynamically */

static void *run(void *arg) {
    job *J = arg;
    int w[32];
    for (;;) {
        uint64_t it = __atomic_fetch_add(&next_item, 1, __ATOMIC_RELAXED);
        if (it >= 4096 * 64) break;
        int s = (int)(it >> 6), r = (int)(it & 63);
        w[0] = s >> 6; w[1] = s & 63;
        if (!reach_bit(P, s, s)) continue;
        if (!good[w[0] | w[1] << 6 | r << 12] || !reach_bit(P - 1, w[1] * 64 + r, s)) continue;
        w[2] = r;
        dfs(J, w, 3);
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

static int cmp64(const void *a, const void *b) { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return (x > y) - (x < y); }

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
    if (argc < 4) { fprintf(stderr, "usage: vper_sym P TABLES DIR [THREADS] [HASHBITS]\n"); return 1; }
    P = atoi(argv[1]); NTH = argc > 4 ? atoi(argv[4]) : 10; if (NTH < 1) NTH = 1; if (NTH > MAXTH) NTH = MAXTH;
    int HB = argc > 5 ? atoi(argv[5]) : 28;
    if (P < 3 || P > 10) { fprintf(stderr, "P must be 3..10\n"); return 1; }
    KMASK = (4 * P == 64) ? UINT64_MAX : ((1ULL << (4 * P)) - 1);
    SWAPM = 0; for (int j = 0; j < P; j++) SWAPM |= 3ULL << (4 * j);
    uint8_t *tab = malloc(1 << 18);
    FILE *f = fopen(argv[2], "rb");
    if (!f || fread(tab, 1, 1 << 18, f) != (1 << 18)) { fprintf(stderr, "tables\n"); return 1; }
    fclose(f);
    for (int s = 0; s < (1 << 18); s++) {
        int rs[3] = {s & 63, (s >> 6) & 63, s >> 12};
        uint32_t c = 0;
        for (int jj = 0; jj < 3; jj++) for (int t = 0; t < 2; t++) for (int i = 0; i < 3; i++)
            c |= (uint32_t)((rs[jj] >> (i + 3 * t)) & 1) << (t * 9 + 3 * jj + i);
        code3[s] = c; good[s] = tab[c] & 1;
    }
    for (int m = 0; m <= P; m++) reach[m] = calloc(4096 * 64, 8);
    for (int u = 0; u < 4096; u++) reach[0][(uint64_t)u * 64 + (u >> 6)] |= 1ULL << (u & 63);
    for (int m = 1; m <= P; m++) for (int x = 0; x < 64; x++) for (int y = 0; y < 64; y++) {
        uint64_t *dst = &reach[m][(uint64_t)(x * 64 + y) * 64];
        for (int z = 0; z < 64; z++) { if (!good[x | y << 6 | z << 12]) continue;
            uint64_t *src = &reach[m - 1][(uint64_t)(y * 64 + z) * 64]; for (int k = 0; k < 64; k++) dst[k] |= src[k]; }
    }
    HMASK = (1ULL << HB) - 1;
    hk = malloc((HMASK + 1) * 8); hv = calloc(HMASK + 1, 2);
    if (!hk || !hv) { fprintf(stderr, "alloc hash\n"); return 1; }
    memset(hk, 0xff, (HMASK + 1) * 8);
    job *J = calloc(NTH, sizeof(job));
    for (int i = 0; i < NTH; i++) J[i].id = i;
    time_t t0 = time(NULL);
    uint64_t words = 0; int it = 1;
    /* checkpoint: magic, P, HB, passes done, converged, last pass seconds, words, hk, hv */
    char ck[4096], cktmp[4200];
    snprintf(ck, sizeof ck, "%s/vper_sym.ckpt", argv[3]);
    snprintf(cktmp, sizeof cktmp, "%s.tmp", ck);
    time_t stop_at = stop_at_from_env();
    int64_t hdr[6] = {0x31304d5953525056LL, P, HB, 0, 0, 0}, last = 0;
    int converged = 0;
    FILE *cf = fopen(ck, "rb");
    if (cf) {
        int64_t h[6];
        read_all(cf, h, 8, 6, ck);
        if (h[0] != hdr[0] || h[1] != P || h[2] != HB) { fprintf(stderr, "%s is for another run\n", ck); return 1; }
        read_all(cf, &words, 8, 1, ck);
        read_all(cf, hk, 8, HMASK + 1, ck);
        read_all(cf, hv, 2, HMASK + 1, ck);
        fclose(cf);
        it = (int)h[3] + 1; converged = (int)h[4]; last = h[5];
        fprintf(stderr, "resumed from %s: %d passes done%s (%lds)\n", ck, (int)h[3],
                converged ? ", converged" : "", (long)(time(NULL) - t0));
    }
#define SAVE_AND_STOP(done, conv) do { \
        hdr[3] = (done); hdr[4] = (conv); hdr[5] = last; \
        FILE *o = fopen(cktmp, "wb"); if (!o) { fprintf(stderr, "cannot write %s\n", cktmp); return 1; } \
        write_all(o, hdr, 8, 6, cktmp); write_all(o, &words, 8, 1, cktmp); \
        write_all(o, hk, 8, HMASK + 1, cktmp); write_all(o, hv, 2, HMASK + 1, cktmp); \
        if (fclose(o) || rename(cktmp, ck)) { fprintf(stderr, "cannot write %s\n", ck); return 1; } \
        printf("interrupted for the job's deadline after %d passes; checkpoint %s (%lds)\n", (int)(done), ck, \
               (long)(time(NULL) - t0)); \
        return EXIT_INTERRUPTED; } while (0)
    if (!converged) {
        for (;; it++) {
            if ((stop_at && last && time(NULL) + last * 11 / 10 > stop_at) || it == test_stop("pass"))
                SAVE_AND_STOP(it - 1, 0);
            time_t ts = time(NULL);
            words = pass(J, 0);
            last = time(NULL) - ts;
            uint64_t used = 0; if (it == 1) for (uint64_t i = 0; i <= HMASK; i++) used += hk[i] != UINT64_MAX;
            fprintf(stderr, "pass %d: %llu words%s (%lds)\n", it, (unsigned long long)words, "", (long)(time(NULL) - t0));
            if (it == 1) { fprintf(stderr, "  key classes: %llu (table %llu)\n", (unsigned long long)used, (unsigned long long)(HMASK + 1));
                if (used > (HMASK + 1) * 7 / 10) { fprintf(stderr, "hash too full\n"); return 1; } }
            if (!changed) break;
            if (it > 20000) { fprintf(stderr, "no convergence\n"); return 2; }
        }
        /* three more passes follow (tight count, tight edges, words on cycles) */
        if ((stop_at && time(NULL) + last * 33 / 10 > stop_at) || test_stop("converged") >= 0) SAVE_AND_STOP(it, 1);
    } else {
        it--;
    }
    int16_t mx = 0; for (uint64_t i = 0; i <= HMASK; i++) if (hk[i] != UINT64_MAX && hv[i] > mx) mx = hv[i];
    printf("vertical period %d: %llu words; Bellman-Ford converged after %d passes (max potential %d): density <= 1/2\n",
           P, (unsigned long long)words, it, mx);
    fflush(stdout);
    pass(J, 1);
    uint64_t nt = 0; for (int i = 0; i < NTH; i++) nt += J[i].cnt;
    printf("tight words: %llu\n", (unsigned long long)nt); fflush(stdout);
    pass(J, 2);
    uint64_t ne = 0; for (int i = 0; i < NTH; i++) ne += J[i].nb;
    uint64_t *E = malloc(ne * 16); uint64_t q = 0;
    for (int i = 0; i < NTH; i++) { for (uint64_t k = 0; k < J[i].nb; k++) { E[2 * q] = J[i].bL[k]; E[2 * q + 1] = J[i].bR[k]; q++; } free(J[i].bL); free(J[i].bR); }
    nodes = malloc(2 * ne * 8);
    for (uint64_t e = 0; e < ne; e++) { nodes[2 * e] = E[2 * e]; nodes[2 * e + 1] = E[2 * e + 1]; }
    qsort(nodes, 2 * ne, 8, cmp64);
    nnodes = 0; for (uint64_t i = 0; i < 2 * ne; i++) if (!nnodes || nodes[nnodes - 1] != nodes[i]) nodes[nnodes++] = nodes[i];
    uint64_t *off = calloc(nnodes + 1, 8); uint32_t *adj = malloc(ne * 4), *src = malloc(ne * 4);
    for (uint64_t e = 0; e < ne; e++) { src[e] = find_node(E[2 * e]); off[src[e] + 1]++; }
    for (uint64_t v = 0; v < nnodes; v++) off[v + 1] += off[v];
    uint64_t *fill = malloc(nnodes * 8); memcpy(fill, off, nnodes * 8);
    for (uint64_t e = 0; e < ne; e++) adj[fill[src[e]]++] = find_node(E[2 * e + 1]);
    free(fill); free(src); free(E);
    scc = malloc(nnodes * 4);
    tarjan(nnodes, off, adj);
    uint64_t oncyc = 0; for (uint64_t v = 0; v < nnodes; v++) oncyc += scc[v] >= 0;
    printf("quotient tight graph: %llu classes, %llu edges stored, %llu classes on cycles\n",
           (unsigned long long)nnodes, (unsigned long long)ne, (unsigned long long)oncyc);
    pass(J, 3);
    uint64_t ce = 0;
    for (int i = 0; i < NTH; i++) { ce += J[i].cnt; for (int c = 0; c < (1 << 18); c++) cyc_win[c] |= J[i].win[c]; }
    uint64_t nw = 0, ng = 0;
    for (int c = 0; c < (1 << 18); c++) { nw += cyc_win[c]; ng += cyc_win[c] && !(tab[c] & 2); }
    printf("words on density-1/2 cycles: %llu; window codes on them: %llu (%llu not allowed) (%lds)\n",
           (unsigned long long)ce, (unsigned long long)nw, (unsigned long long)ng, (long)(time(NULL) - t0));
    char path[4096];
    snprintf(path, sizeof path, "%s/cyc_windows.bin", argv[3]);
    f = fopen(path, "wb"); fwrite(cyc_win, 1, 1 << 18, f); fclose(f);
    snprintf(path, sizeof path, "%s/cyc_words.bin", argv[3]);
    f = fopen(path, "wb"); for (int i = 0; i < NTH; i++) fwrite(J[i].cw, P, J[i].ncw, f); fclose(f);
    remove(ck);
    return 0;
}

/* Repair region of a carried strip certificate (roadmap S.6b, 2026-12-10).

   Given integer weights w(e) of the product graph under carried letter potentials (w = D chi - phi(lb)
   + phi(lt), lb/lt the two letters an edge reads), find a set Q of letters such that the graph without
   the edges reading a letter of Q has no positive cycle, and feasible potentials h of that graph:
   longest-path relaxation (SPFA) from H0; on a positive cycle of the predecessor graph, free the
   letters of the cycle that are marked uncertain (all of its letters if none is), disable every edge
   reading a freed letter, and continue from the current potentials.  The LP then only has to choose
   phi on Q and h near the disabled edges.

   input  IN (binary): int64 n, int64 m, int64 nl, int32 s[m], int32 t[m], int64 w[m], int32 lt[m],
          int32 lb[m], uint8 uncertain[nl], int64 h0[n]
   output OUT: int64 nq, int32 q[nq] (freed letters), int64 h[n] (feasible on the remaining edges)
   stdout: "cycles C freed NQ disabled_edges E relaxations R"
   usage: repair_region IN OUT */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int64_t n, m, nl;
static int32_t *S_, *T_, *LT, *LB;
static int64_t *W;
static uint8_t *UNC, *freed, *off_e;

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: repair_region IN OUT\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(&n, 8, 1, f) != 1 || fread(&m, 8, 1, f) != 1 || fread(&nl, 8, 1, f) != 1) { fprintf(stderr, "bad input\n"); return 2; }
    S_ = malloc(4 * m); T_ = malloc(4 * m); W = malloc(8 * m); LT = malloc(4 * m); LB = malloc(4 * m);
    UNC = malloc(nl); int64_t *h = malloc(8 * n);
    if (fread(S_, 4, m, f) != (size_t)m || fread(T_, 4, m, f) != (size_t)m || fread(W, 8, m, f) != (size_t)m ||
        fread(LT, 4, m, f) != (size_t)m || fread(LB, 4, m, f) != (size_t)m || fread(UNC, 1, nl, f) != (size_t)nl ||
        fread(h, 8, n, f) != (size_t)n) { fprintf(stderr, "short input\n"); return 2; }
    fclose(f);
    /* out-adjacency and letter -> edges */
    int64_t *off = calloc(n + 1, 8), *adj = malloc(8 * m), *loff = calloc(nl + 1, 8), *ladj = malloc(16 * m);
    for (int64_t e = 0; e < m; e++) { off[S_[e] + 1]++; loff[LT[e] + 1]++; loff[LB[e] + 1]++; }
    for (int64_t v = 0; v < n; v++) off[v + 1] += off[v];
    for (int64_t l = 0; l < nl; l++) loff[l + 1] += loff[l];
    int64_t *pos = malloc(8 * (n > nl ? n : nl) + 8);
    memcpy(pos, off, 8 * n);
    for (int64_t e = 0; e < m; e++) adj[pos[S_[e]]++] = e;
    memcpy(pos, loff, 8 * nl);
    for (int64_t e = 0; e < m; e++) { ladj[pos[LT[e]]++] = e; if (LB[e] != LT[e]) ladj[pos[LB[e]]++] = e; }
    free(pos);
    freed = calloc(nl, 1); off_e = calloc(m, 1);
    int64_t *pred = malloc(8 * n), *q = malloc(8 * (n + 1)); char *inq = calloc(n, 1);
    int64_t cycles = 0, nfreed = 0, ndis = 0, relax = 0;
    int32_t *qlist = malloc(4 * nl);
    for (;;) {
        int64_t qh = 0, qt = 0, nextcheck = relax + 2 * m + n, found = -1;
        for (int64_t v = 0; v < n; v++) { pred[v] = -1; q[qt++] = v; inq[v] = 1; }
        qt %= (n + 1);
        while (qh != qt && found < 0) {
            int64_t v = q[qh]; qh = (qh + 1) % (n + 1); inq[v] = 0;
            for (int64_t i = off[v]; i < off[v + 1]; i++) {
                int64_t e = adj[i];
                if (off_e[e]) continue;
                int64_t u = T_[e];
                __int128 cand = (__int128)h[v] + W[e];
                if (cand > h[u]) {
                    if (cand > (__int128)INT64_MAX / 4) { fprintf(stderr, "overflow\n"); return 3; }
                    h[u] = (int64_t)cand; pred[u] = e; relax++;
                    if (!inq[u]) { q[qt] = u; qt = (qt + 1) % (n + 1); inq[u] = 1; }
                }
            }
            if (relax >= nextcheck) {
                nextcheck = relax + 2 * m + n;
                char *seen = calloc(n, 1);
                for (int64_t s0 = 0; s0 < n && found < 0; s0++) {
                    if (seen[s0] || pred[s0] < 0) continue;
                    int64_t u = s0;
                    while (u >= 0 && pred[u] >= 0 && !off_e[pred[u]] && seen[u] == 0) { seen[u] = 2; u = S_[pred[u]]; }
                    if (u >= 0 && pred[u] >= 0 && !off_e[pred[u]] && seen[u] == 2) found = u;
                    for (int64_t w2 = s0; w2 >= 0 && pred[w2] >= 0 && seen[w2] == 2; w2 = S_[pred[w2]]) seen[w2] = 1;
                }
                free(seen);
            }
        }
        if (found < 0) break;
        /* the cycle through found: free its uncertain letters (all if none) */
        cycles++;
        int any = 0;
        for (int pass = 0; pass < 2 && !any; pass++) {
            int64_t v2 = found;
            do {
                int64_t e = pred[v2];
                int32_t ls[2] = {LT[e], LB[e]};
                for (int j = 0; j < 2; j++)
                    if ((pass == 1 || UNC[ls[j]]) && !freed[ls[j]]) {
                        freed[ls[j]] = 1; qlist[nfreed++] = ls[j]; any = 1;
                        for (int64_t i = loff[ls[j]]; i < loff[ls[j] + 1]; i++) if (!off_e[ladj[i]]) { off_e[ladj[i]] = 1; ndis++; }
                    }
                v2 = S_[e];
            } while (v2 != found);
        }
        if (cycles % 100 == 0) fprintf(stderr, "cycles %lld, freed %lld letters, %lld edges disabled\n", (long long)cycles, (long long)nfreed, (long long)ndis);
    }
    printf("cycles %lld freed %lld disabled_edges %lld relaxations %lld\n", (long long)cycles, (long long)nfreed, (long long)ndis, (long long)relax);
    FILE *o = fopen(argv[2], "wb");
    fwrite(&nfreed, 8, 1, o); fwrite(qlist, 4, nfreed, o); fwrite(h, 8, n, o);
    fclose(o);
    return 0;
}

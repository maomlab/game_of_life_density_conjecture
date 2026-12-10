/* Cycle separation for the phi-only cutting-plane LP (roadmap S.6b, 2026-12-10), derived from
   repair_region.c: SPFA from H0 on integer weights; each positive cycle of the predecessor graph is
   written out and its edges are disabled; continue until no positive cycle is left or MAXC cycles were
   found.  With 0 cycles found, the final potentials prove max cycle mean <= 0 on the whole graph.
   input IN: int64 n, int64 m, int32 s[m], int32 t[m], int64 w[m], int64 h0[n]
   output OUT: int64 ncyc, then per cycle int64 len, int32 edges[len]; then int64 h[n]
   stdout: "cycles C relaxations R"
   usage: cycle_sep IN OUT MAXC

   (original header of repair_region.c follows)
   Repair region of a carried strip certificate (roadmap S.6b, 2026-12-10).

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

static int64_t n, m;
static int32_t *S_, *T_;
static int64_t *W;
static uint8_t *off_e;

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: repair_region IN OUT\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (argc < 4) { fprintf(stderr, "usage: cycle_sep IN OUT MAXC\n"); return 2; }
    int64_t maxc = atoll(argv[3]);
    if (!f || fread(&n, 8, 1, f) != 1 || fread(&m, 8, 1, f) != 1) { fprintf(stderr, "bad input\n"); return 2; }
    S_ = malloc(4 * m); T_ = malloc(4 * m); W = malloc(8 * m); int64_t *h = malloc(8 * n);
    if (fread(S_, 4, m, f) != (size_t)m || fread(T_, 4, m, f) != (size_t)m || fread(W, 8, m, f) != (size_t)m ||
        fread(h, 8, n, f) != (size_t)n) { fprintf(stderr, "short input\n"); return 2; }
    fclose(f);
    /* out-adjacency and letter -> edges */
    int64_t *off = calloc(n + 1, 8), *adj = malloc(8 * m);
    for (int64_t e = 0; e < m; e++) off[S_[e] + 1]++;
    for (int64_t v = 0; v < n; v++) off[v + 1] += off[v];
    int64_t *pos = malloc(8 * n + 8);
    memcpy(pos, off, 8 * n);
    for (int64_t e = 0; e < m; e++) adj[pos[S_[e]]++] = e;
    free(pos);
    off_e = calloc(m, 1);
    FILE *o = fopen(argv[2], "wb");
    int64_t zero = 0; fwrite(&zero, 8, 1, o);           /* cycle count, patched at the end */
    int32_t *cyc = malloc(4 * (n + 1));
    int64_t *pred = malloc(8 * n), *q = malloc(8 * (n + 1)); char *inq = calloc(n, 1);
    int64_t cycles = 0, relax = 0;
    int64_t qh = 0, qt = 0, nextcheck = 2 * m + n;
    for (int64_t v = 0; v < n; v++) { pred[v] = -1; q[qt++] = v; inq[v] = 1; }
    qt %= (n + 1);
    char *seen = malloc(n);
    while (qh != qt && cycles < maxc) {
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
            /* every cycle of the predecessor graph (at most one per component) is positive: write them
               all, disable their edges, and go on with the same queue */
            nextcheck = relax + (2 * m + n) / 4;
            memset(seen, 0, n);
            int64_t before = cycles;
            for (int64_t s0 = 0; s0 < n && cycles < maxc; s0++) {
                if (seen[s0] || pred[s0] < 0) continue;
                int64_t u = s0, found = -1;
                while (u >= 0 && pred[u] >= 0 && !off_e[pred[u]] && seen[u] == 0) { seen[u] = 2; u = S_[pred[u]]; }
                if (u >= 0 && pred[u] >= 0 && !off_e[pred[u]] && seen[u] == 2) found = u;
                if (found >= 0) {
                    int64_t len = 0, v2 = found;
                    do { int64_t e = pred[v2]; cyc[len++] = (int32_t)e; v2 = S_[e]; } while (v2 != found && len <= n);
                    __int128 sum = 0;
                    for (int64_t i = 0; i < len; i++) sum += W[cyc[i]];
                    if (sum > 0) {
                        for (int64_t i = 0; i < len; i++) off_e[cyc[i]] = 1;
                        fwrite(&len, 8, 1, o); fwrite(cyc, 4, len, o);
                        cycles++;
                    }
                }
                for (int64_t w2 = s0; w2 >= 0 && pred[w2] >= 0 && seen[w2] == 2; w2 = S_[pred[w2]]) seen[w2] = 1;
            }
            if (cycles > before) fprintf(stderr, "scan: %lld cycles (total %lld) after %lld relaxations\n", (long long)(cycles - before), (long long)cycles, (long long)relax);
        }
    }
    printf("cycles %lld relaxations %lld\n", (long long)cycles, (long long)relax);
    fwrite(h, 8, n, o);
    fseek(o, 0, SEEK_SET); fwrite(&cycles, 8, 1, o);
    fclose(o);
    return 0;
}

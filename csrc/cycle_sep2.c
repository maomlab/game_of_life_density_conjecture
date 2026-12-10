/* Positive-cycle separation with immediate detection (roadmap X.4 / S.6b, 2026-12-10).

   Same input, output and usage as cycle_sep.c, but the longest-path relaxation keeps its predecessor
   tree as a preorder thread (Tarjan's subtree disassembly, the BFCT of Cherkassky and Goldberg): when
   the label of u rises through the edge (v, u), the subtree of u is walked first; if v lies in it, the
   tree path u -> v and the edge (v, u) form a cycle of positive weight h(v) + w - h(u) > 0 (tree edges are
   tight), which is written out and whose edges are disabled; otherwise the subtree is taken out of the
   tree (its vertices are skipped until their labels rise again) and u hangs below v.  No positive cycle
   is pumped, so the labels stay near the warm start.  With 0 cycles found, the final potentials prove
   max cycle mean <= 0 on the whole graph; in general they are feasible on the edges left enabled.
   input IN: int64 n, int64 m, int32 s[m], int32 t[m], int64 w[m], int64 h0[n]
   output OUT: int64 ncyc, then per cycle int64 len, int32 edges[len]; then int64 h[n]
   stdout: "cycles C relaxations R"
   usage: cycle_sep2 IN OUT MAXC */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: cycle_sep2 IN OUT MAXC\n"); return 2; }
    int64_t n, m, maxc = atoll(argv[3]);
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(&n, 8, 1, f) != 1 || fread(&m, 8, 1, f) != 1) { fprintf(stderr, "bad input\n"); return 2; }
    int32_t *S_ = malloc(4 * m), *T_ = malloc(4 * m);
    int64_t *W = malloc(8 * m), *h = malloc(8 * n);
    if (fread(S_, 4, m, f) != (size_t)m || fread(T_, 4, m, f) != (size_t)m || fread(W, 8, m, f) != (size_t)m ||
        fread(h, 8, n, f) != (size_t)n) { fprintf(stderr, "short input\n"); return 2; }
    fclose(f);
    int64_t *off = calloc(n + 1, 8), *adj = malloc(8 * m), *pos = malloc(8 * n + 8);
    for (int64_t e = 0; e < m; e++) off[S_[e] + 1]++;
    for (int64_t v = 0; v < n; v++) off[v + 1] += off[v];
    memcpy(pos, off, 8 * n);
    for (int64_t e = 0; e < m; e++) adj[pos[S_[e]]++] = e;
    free(pos);
    uint8_t *off_e = calloc(m, 1);
    /* preorder thread over n vertices and a head sentinel n (depth -1); -1 ends it */
    int64_t H = n;
    int64_t *nxt = malloc(8 * (n + 1)), *prv = malloc(8 * (n + 1)), *pe = malloc(8 * n);
    int32_t *dep = malloc(4 * (n + 1));
    uint8_t *intree = malloc(n), *inq = malloc(n);
    for (int64_t v = 0; v < n; v++) { nxt[v] = v + 1 < n ? v + 1 : -1; prv[v] = v ? v - 1 : H; dep[v] = 0; pe[v] = -1; intree[v] = 1; inq[v] = 1; }
    nxt[H] = n ? 0 : -1; prv[H] = -1; dep[H] = -1;
    int64_t *q = malloc(8 * (n + 1)), qh = 0, qt = 0;
    for (int64_t v = 0; v < n; v++) q[qt++] = v;
    qt %= (n + 1);
    int32_t *cyc = malloc(4 * (n + 1));
    FILE *o = fopen(argv[2], "wb");
    int64_t zero = 0; fwrite(&zero, 8, 1, o);
    int64_t cycles = 0, relax = 0;
    for (;;) {
    while (qh != qt && cycles < maxc) {
        int64_t v = q[qh]; qh = (qh + 1) % (n + 1); inq[v] = 0;
        if (!intree[v]) continue;              /* an ancestor rose: v will rise again through it */
        for (int64_t i = off[v]; i < off[v + 1] && intree[v]; i++) {
            int64_t e = adj[i];
            if (off_e[e]) continue;
            int64_t u = T_[e];
            __int128 cand = (__int128)h[v] + W[e];
            if (cand <= h[u]) continue;
            if (cand > (__int128)INT64_MAX / 4) { fprintf(stderr, "overflow\n"); return 3; }
            relax++;
            int64_t x = -1;
            int found = (u == v);
            if (!found && intree[u]) {
                int32_t d = dep[u];
                for (x = nxt[u]; x != -1 && dep[x] > d; x = nxt[x])
                    if (x == v) { found = 1; break; }
            }
            if (found) {                        /* cycle: e, then the tree path from v up to u */
                int64_t len = 0, y = v;
                cyc[len++] = (int32_t)e;
                while (y != u) { cyc[len++] = (int32_t)pe[y]; y = S_[pe[y]]; }
                for (int64_t j = 0; j < len; j++) off_e[cyc[j]] = 1;
                fwrite(&len, 8, 1, o); fwrite(cyc, 4, len, o);
                if (++cycles >= maxc) break;
                continue;
            }
            if (intree[u]) {                    /* take the subtree of u (u included) out of the thread */
                for (int64_t y = nxt[u]; y != x; y = nxt[y]) intree[y] = 0;
                int64_t p = prv[u];
                nxt[p] = x;
                if (x != -1) prv[x] = p;
            }
            h[u] = (int64_t)cand; pe[u] = e; dep[u] = dep[v] + 1; intree[u] = 1;
            nxt[u] = nxt[v]; if (nxt[v] != -1) prv[nxt[v]] = u;
            nxt[v] = u; prv[u] = v;
            if (!inq[u]) { q[qt] = u; qt = (qt + 1) % (n + 1); inq[u] = 1; }
        }
    }
    if (cycles >= maxc) break;
    /* a vertex skipped while out of the tree is rescanned when an ancestor's rise reaches it; a disabled
       tree edge can cut that chain, so sweep every enabled edge and requeue the sources (as roots) of
       violated ones until none is left */
    int64_t viol = 0;
    for (int64_t e = 0; e < m; e++) {
        if (off_e[e] || (__int128)h[S_[e]] + W[e] <= h[T_[e]]) continue;
        int64_t v = S_[e];
        viol++;
        if (!intree[v]) {
            dep[v] = 0; pe[v] = -1; intree[v] = 1;
            nxt[v] = nxt[H]; if (nxt[H] != -1) prv[nxt[H]] = v; nxt[H] = v; prv[v] = H;
        }
        if (!inq[v]) { q[qt] = v; qt = (qt + 1) % (n + 1); inq[v] = 1; }
    }
    if (!viol) break;
    fprintf(stderr, "sweep: %lld violated edges requeued\n", (long long)viol);
    }
    printf("cycles %lld relaxations %lld\n", (long long)cycles, (long long)relax);
    fwrite(h, 8, n, o);
    fseek(o, 0, SEEK_SET); fwrite(&cycles, 8, 1, o);
    fclose(o);
    return 0;
}

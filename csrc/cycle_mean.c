/* Exact maximum cycle mean of an integer-weighted digraph (compute roadmap G.2, 2026-12-05).

   For a strip certificate the best slack of the letter potentials phi is the maximum cycle mean of
   the product graph with weights w(e) = D chi(e) - phi(k', bot) + phi(k, top) (paper/
   period2_compute_roadmap, prop:elim), in units of 1/D.  This program computes it exactly:

   1. Howard's policy iteration (Cochet-Terrasson, Cohen, Gaubert, McGettrick, Quadrat 1998) in
      double precision finds a candidate optimal cycle; its exact mean is S/L (integers).
   2. Integer Bellman-Ford (longest paths, Gauss-Seidel sweeps, int64 with overflow checks) on the
      weights L w(e) - S must converge: then no cycle has mean above S/L.  Step 2 makes the result
      independent of the floating-point step: the answer is either certified or reported as not.

   input  (binary, little-endian): int64 n, int64 m, int32 s[m], int32 t[m], int64 w[m]
   output (stdout): "S L certified|uncertified sweeps" and, with a second argument, the vertex
          potentials h (int64[n], longest-path values of L w - S, INT64_MIN where unreachable) and
          the tight-edge flags (uint8[m]: h(t) == h(s) + L w(e) - S on the final potentials).
   usage: cycle_mean IN [OUT] */
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int64_t n, m;
static int32_t *S_, *T_;
static int64_t *Wt;

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: cycle_mean IN [OUT]\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(&n, 8, 1, f) != 1 || fread(&m, 8, 1, f) != 1) { fprintf(stderr, "bad input\n"); return 2; }
    S_ = malloc(4 * m); T_ = malloc(4 * m); Wt = malloc(8 * m);
    if (fread(S_, 4, m, f) != (size_t)m || fread(T_, 4, m, f) != (size_t)m || fread(Wt, 8, m, f) != (size_t)m) {
        fprintf(stderr, "short input\n"); return 2;
    }
    fclose(f);
    /* out-adjacency (CSR) */
    int64_t *off = calloc(n + 1, 8), *adj = malloc(8 * m);
    for (int64_t e = 0; e < m; e++) off[S_[e] + 1]++;
    for (int64_t v = 0; v < n; v++) off[v + 1] += off[v];
    int64_t *pos = malloc(8 * n); memcpy(pos, off, 8 * n);
    for (int64_t e = 0; e < m; e++) adj[pos[S_[e]]++] = e;
    /* keep vertices with an out-edge inside the kept set (iteratively drop sinks) */
    char *alive = malloc(n); int64_t *outdeg = malloc(8 * n);
    for (int64_t v = 0; v < n; v++) { alive[v] = 1; outdeg[v] = off[v + 1] - off[v]; }
    int64_t *indeg_off = calloc(n + 1, 8), *radj = malloc(8 * m);
    for (int64_t e = 0; e < m; e++) indeg_off[T_[e] + 1]++;
    for (int64_t v = 0; v < n; v++) indeg_off[v + 1] += indeg_off[v];
    memcpy(pos, indeg_off, 8 * n);
    for (int64_t e = 0; e < m; e++) radj[pos[T_[e]]++] = e;
    int64_t *stack = malloc(8 * n), sp = 0;
    for (int64_t v = 0; v < n; v++) if (outdeg[v] == 0) { alive[v] = 0; stack[sp++] = v; }
    while (sp) {
        int64_t u = stack[--sp];
        for (int64_t i = indeg_off[u]; i < indeg_off[u + 1]; i++) {
            int64_t e = radj[i], v = S_[e];
            if (alive[v] && --outdeg[v] == 0) { alive[v] = 0; stack[sp++] = v; }
        }
    }
    int64_t nalive = 0;
    for (int64_t v = 0; v < n; v++) nalive += alive[v];
    if (nalive == 0) { printf("acyclic\n"); return 0; }
    /* Howard's policy iteration (maximum cycle mean) */
    int64_t *pol = malloc(8 * n);
    double *lam = malloc(8 * n), *x = malloc(8 * n);
    int64_t *cyc_root = malloc(8 * n), *mark = malloc(8 * n);
    for (int64_t v = 0; v < n; v++) {
        pol[v] = -1;
        if (!alive[v]) continue;
        double best = -INFINITY;
        for (int64_t i = off[v]; i < off[v + 1]; i++) {
            int64_t e = adj[i];
            if (alive[T_[e]] && (double)Wt[e] > best) { best = (double)Wt[e]; pol[v] = e; }
        }
    }
    int64_t bestS = 0, bestL = 1;
    int iter;
    for (iter = 0; iter < 100000; iter++) {
        /* value determination on the functional graph v -> T[pol[v]] */
        for (int64_t v = 0; v < n; v++) mark[v] = -1;
        int64_t stamp = 0;
        for (int64_t v0 = 0; v0 < n; v0++) {
            if (!alive[v0] || mark[v0] != -1) continue;
            int64_t v = v0; stamp++;
            while (mark[v] == -1) { mark[v] = -2 - stamp; v = T_[pol[v]]; }   /* walk until a seen vertex */
            if (mark[v] == -2 - stamp) {                                       /* new cycle found at v */
                int64_t Ssum = 0, L = 0, u = v;
                do { Ssum += Wt[pol[u]]; L++; u = T_[pol[u]]; } while (u != v);
                double lm = (double)Ssum / (double)L;
                u = v; x[v] = 0.0;
                do { lam[u] = lm; cyc_root[u] = v; mark[u] = v; u = T_[pol[u]]; } while (u != v);
                /* biases along the cycle: x(u) = w - lam + x(next), with x(v) = 0 */
                int64_t *cyc = malloc(8 * L); int64_t k = 0; u = v;
                do { cyc[k++] = u; u = T_[pol[u]]; } while (u != v);
                for (int64_t j = L - 1; j >= 1; j--) {
                    int64_t a = cyc[j], b = cyc[(j + 1) % L];
                    x[a] = (double)Wt[pol[a]] - lm + x[b];
                }
                free(cyc);
            }
            /* tree vertices on the path from v0: assign in reverse order */
            int64_t *path = NULL; int64_t pl = 0, cap = 0; int64_t u = v0;
            while (mark[u] < -1) {
                if (pl == cap) { cap = cap ? 2 * cap : 64; path = realloc(path, 8 * cap); }
                path[pl++] = u; u = T_[pol[u]];
            }
            for (int64_t j = pl - 1; j >= 0; j--) {
                int64_t a = path[j], b = T_[pol[a]];
                lam[a] = lam[b]; cyc_root[a] = cyc_root[b]; mark[a] = cyc_root[b];
                x[a] = (double)Wt[pol[a]] - lam[a] + x[b];
            }
            free(path);
        }
        /* policy improvement */
        int64_t changed = 0;
        for (int64_t v = 0; v < n; v++) {          /* first: better cycle mean reachable */
            if (!alive[v]) continue;
            double bl = lam[v]; int64_t be = -1;
            for (int64_t i = off[v]; i < off[v + 1]; i++) {
                int64_t e = adj[i], u = T_[e];
                if (alive[u] && lam[u] > bl + 1e-12 * (1 + fabs(bl))) { bl = lam[u]; be = e; }
            }
            if (be >= 0) { pol[v] = be; changed++; }
        }
        if (!changed) {
            for (int64_t v = 0; v < n; v++) {      /* then: better bias at equal mean */
                if (!alive[v]) continue;
                double bv = x[v]; int64_t be = -1;
                for (int64_t i = off[v]; i < off[v + 1]; i++) {
                    int64_t e = adj[i], u = T_[e];
                    if (!alive[u] || fabs(lam[u] - lam[v]) > 1e-12 * (1 + fabs(lam[v]))) continue;
                    double val = (double)Wt[e] - lam[v] + x[u];
                    if (val > bv + 1e-9 * (1 + fabs(bv))) { bv = val; be = e; }
                }
                if (be >= 0) { pol[v] = be; changed++; }
            }
        }
        if (!changed) break;
    }
    /* the best cycle of the final policy, exactly */
    double bestlam = -INFINITY; int64_t broot = -1;
    for (int64_t v = 0; v < n; v++) if (alive[v] && lam[v] > bestlam) { bestlam = lam[v]; broot = cyc_root[v]; }
    {
        int64_t u = broot; bestS = 0; bestL = 0;
        do { bestS += Wt[pol[u]]; bestL++; u = T_[pol[u]]; } while (u != broot);
    }
    fprintf(stderr, "howard: %d iterations, cycle mean %lld/%lld = %.12g\n", iter, (long long)bestS, (long long)bestL,
            (double)bestS / bestL);
    /* integer Bellman-Ford confirmation on L w - S (longest paths from every vertex); if it does not
       converge, a positive cycle of the predecessor graph has a larger mean: take it and repeat */
    int64_t *h = malloc(8 * n), *pred = malloc(8 * n);
    int certified = 0; int64_t sweeps = 0; int rounds;
    for (rounds = 0; rounds < 1000 && !certified; rounds++) {
        for (int64_t v = 0; v < n; v++) { h[v] = 0; pred[v] = -1; }
        int64_t lastch = -1;
        int64_t cap = n + 2;
        for (sweeps = 0; sweeps < cap; sweeps++) {
            int64_t ch = 0;
            for (int64_t e = 0; e < m; e++) {
                __int128 cand = (__int128)h[S_[e]] + (__int128)bestL * Wt[e] - bestS;
                if (cand > h[T_[e]]) {
                    if (cand > (__int128)INT64_MAX / 2) { fprintf(stderr, "overflow\n"); return 3; }
                    h[T_[e]] = (int64_t)cand; pred[T_[e]] = e; ch++; lastch = T_[e];
                }
            }
            if (!ch) { certified = 1; break; }
            if (sweeps >= 64 && (sweeps & 63) == 0) {
                /* look for a cycle in the predecessor graph (it then has positive weight) */
                char *seen = calloc(n, 1); int64_t u = lastch, steps = 0;
                while (u >= 0 && pred[u] >= 0 && !seen[u] && steps < n) { seen[u] = 1; u = S_[pred[u]]; steps++; }
                free(seen);
                if (u >= 0 && pred[u] >= 0 && steps < n) {
                    int64_t Ssum = 0, L = 0, v = u;
                    do { Ssum += Wt[pred[v]]; L++; v = S_[pred[v]]; } while (v != u && L <= n);
                    if (v == u && (__int128)Ssum * bestL > (__int128)bestS * L) {
                        fprintf(stderr, "correction %d: cycle mean %lld/%lld > %lld/%lld\n", rounds,
                                (long long)Ssum, (long long)L, (long long)bestS, (long long)bestL);
                        bestS = Ssum; bestL = L;
                        break;                          /* restart Bellman-Ford with the new mean */
                    }
                }
            }
        }
    }
    printf("%lld %lld %s %lld\n", (long long)bestS, (long long)bestL, certified ? "certified" : "uncertified",
           (long long)sweeps);
    if (argc > 2) {
        FILE *o = fopen(argv[2], "wb");
        fwrite(h, 8, n, o);
        uint8_t *tight = malloc(m);
        for (int64_t e = 0; e < m; e++)
            tight[e] = (uint8_t)((__int128)h[T_[e]] == (__int128)h[S_[e]] + (__int128)bestL * Wt[e] - bestS);
        fwrite(tight, 1, m, o);
        fclose(o);
    }
    return certified ? 0 : 1;
}

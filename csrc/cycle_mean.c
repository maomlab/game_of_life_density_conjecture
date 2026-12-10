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
   With a third argument H0 (int64[n] initial potentials) it first tries to prove max cycle mean <= 0
   by longest-path relaxation from H0 (warm start, 2026-12-11), and runs Howard only if that fails.
   A fourth argument "feas" stops at the first positive cycle found (printed with flag "positive").
   usage: cycle_mean IN [OUT [H0 [feas]]] */
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int64_t n, m;
static int32_t *S_, *T_;
static int64_t *Wt;

/* queue-based longest-path relaxation (SPFA) of L w - S starting from h (modified in place).
   Returns 0 when it converges (no cycle of mean above S/L), 1 when a cycle of larger mean was found
   in the predecessor graph (its sum and length in *Sn, *Ln), 3 on overflow. */
static int spfa(int64_t *off, int64_t *adj, int64_t *h, int64_t *pred, int64_t *q, char *inq,
                int64_t S, int64_t L, int64_t *Sn, int64_t *Ln, int64_t *relax_out) {
    int64_t qh = 0, qt = 0, relax = 0, nextcheck = 4 * m + n;
    for (int64_t v = 0; v < n; v++) { pred[v] = -1; q[qt++] = v; inq[v] = 1; }
    qt %= (n + 1);
    while (qh != qt) {
        int64_t v = q[qh]; qh = (qh + 1) % (n + 1); inq[v] = 0;
        for (int64_t i = off[v]; i < off[v + 1]; i++) {
            int64_t e = adj[i], u = T_[e];
            __int128 cand = (__int128)h[v] + (__int128)L * Wt[e] - S;
            if (cand > h[u]) {
                if (cand > (__int128)INT64_MAX / 2) { fprintf(stderr, "overflow\n"); return 3; }
                h[u] = (int64_t)cand; pred[u] = e; relax++;
                if (!inq[u]) { q[qt] = u; qt = (qt + 1) % (n + 1); inq[u] = 1; }
            }
        }
        if (relax >= nextcheck) {         /* a cycle in the predecessor graph has positive weight */
            nextcheck = relax + 4 * m + n;
            char *seen = calloc(n, 1); int64_t found = -1;
            for (int64_t s0 = 0; s0 < n && found < 0; s0++) {
                if (seen[s0] || pred[s0] < 0) continue;
                int64_t u = s0, steps = 0;
                while (u >= 0 && pred[u] >= 0 && seen[u] == 0 && steps <= n) { seen[u] = 2; u = S_[pred[u]]; steps++; }
                if (u >= 0 && pred[u] >= 0 && seen[u] == 2) found = u;
                for (int64_t w2 = s0; w2 >= 0 && pred[w2] >= 0 && seen[w2] == 2; w2 = S_[pred[w2]]) seen[w2] = 1;
            }
            free(seen);
            if (found >= 0) {
                int64_t Ssum = 0, Lc = 0, v2 = found;
                do { Ssum += Wt[pred[v2]]; Lc++; v2 = S_[pred[v2]]; } while (v2 != found && Lc <= n);
                if (v2 == found && (__int128)Ssum * L > (__int128)S * Lc) {
                    *Sn = Ssum; *Ln = Lc; *relax_out = relax; return 1;
                }
            }
        }
    }
    *relax_out = relax;
    return 0;
}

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
    int64_t *h = malloc(8 * n), *pred = malloc(8 * n);
    int64_t *q = malloc(8 * (n + 1)); char *inq = malloc(n);
    int64_t bestS = 0, bestL = 1;
    if (argc > 3) {
        /* (2026-12-11) warm start: prove max cycle mean <= 0 by integer longest-path relaxation from
           the given potentials (int64[n], e.g. -D h of the floating LP); this is a complete proof when
           it converges, and needs only the corrections the rounding introduced.  On a positive cycle,
           fall back to Howard. */
        FILE *g = fopen(argv[3], "rb");
        if (!g || fread(h, 8, n, g) != (size_t)n) { fprintf(stderr, "bad warm start\n"); return 2; }
        fclose(g);
        int64_t Sn, Ln, rl;
        int r = spfa(off, adj, h, pred, q, inq, 0, 1, &Sn, &Ln, &rl);
        if (r == 3) return 3;
        if (r == 0) {
            fprintf(stderr, "warm start: max cycle mean <= 0 certified after %lld relaxations\n", (long long)rl);
            int certified = 1; int64_t sweeps = rl;
            printf("%lld %lld %s %lld\n", 0LL, 1LL, "certified", (long long)sweeps);
            if (argc > 2) {
                FILE *o = fopen(argv[2], "wb");
                fwrite(h, 8, n, o);
                uint8_t *tight = malloc(m);
                for (int64_t e = 0; e < m; e++)
                    tight[e] = (uint8_t)((__int128)h[T_[e]] == (__int128)h[S_[e]] + Wt[e]);
                fwrite(tight, 1, m, o);
                fclose(o);
            }
            return certified ? 0 : 1;
        }
        if (argc > 4 && strcmp(argv[4], "feas") == 0) {   /* feasibility only: the positive cycle is the witness */
            printf("%lld %lld %s %lld\n", (long long)Sn, (long long)Ln, "positive", (long long)rl);
            return 1;
        }
        fprintf(stderr, "warm start: a positive cycle (%lld/%lld); Howard\n", (long long)Sn, (long long)Ln);
    }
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
    int certified = 0; int64_t sweeps = 0; int rounds;
    for (rounds = 0; rounds < 1000 && !certified; rounds++) {
        for (int64_t v = 0; v < n; v++) h[v] = 0;
        int64_t Sn, Ln;
        int r = spfa(off, adj, h, pred, q, inq, bestS, bestL, &Sn, &Ln, &sweeps);
        if (r == 3) return 3;
        if (r == 1) {
            fprintf(stderr, "correction %d: cycle mean %lld/%lld > %lld/%lld\n", rounds,
                    (long long)Sn, (long long)Ln, (long long)bestS, (long long)bestL);
            bestS = Sn; bestL = Ln;
        } else certified = 1;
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

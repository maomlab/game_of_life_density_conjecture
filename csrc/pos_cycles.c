/* Pricing oracle for row generation ([WS] E.4, proc:rowgen, 2026-12-13).

   Howard's policy iteration for the maximum cycle mean (Cochet-Terrasson, Cohen, Gaubert, McGettrick,
   Quadrat 1998), in double precision, on a digraph in which every vertex has an out-edge (the cycle edges of
   a strip product).  At the end every vertex v carries the mean eta(v) of the policy cycle it drains into;
   the policy graph has one cycle per component.  Output: the maximum mean, and the edges of every policy
   cycle whose mean exceeds ETA + TOL (one cycle per policy component, so many per call): these are the rows
   to add to the restricted LP.  Floating point only: certification is the exact check's job.

   input (binary): int64 n, int64 m, int32 s[m], int32 t[m], double w[m]
   output (binary OUT): int64 count, int64 edge ids[count]; stdout: "max_mean cycles_added iterations"
   With a fifth argument EH, also double eta[n] and h[n] (vertices without an out-edge: undefined).
   usage: pos_cycles IN OUT ETA TOL [EH] */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: pos_cycles IN OUT ETA TOL\n"); return 2; }
    double ETA = atof(argv[3]), TOL = atof(argv[4]);
    FILE *f = fopen(argv[1], "rb");
    int64_t n, m;
    if (!f || fread(&n, 8, 1, f) != 1 || fread(&m, 8, 1, f) != 1) { fprintf(stderr, "bad input\n"); return 2; }
    int32_t *s = malloc(4 * m), *t = malloc(4 * m);
    double *w = malloc(8 * m);
    if (fread(s, 4, m, f) != (size_t)m || fread(t, 4, m, f) != (size_t)m || fread(w, 8, m, f) != (size_t)m) {
        fprintf(stderr, "short input\n"); return 2;
    }
    fclose(f);
    int64_t *off = calloc(n + 1, 8), *adj = malloc(8 * m);
    for (int64_t e = 0; e < m; e++) off[s[e] + 1]++;
    for (int64_t v = 0; v < n; v++) off[v + 1] += off[v];
    int64_t *pos = malloc(8 * n);
    memcpy(pos, off, 8 * n);
    for (int64_t e = 0; e < m; e++) adj[pos[s[e]]++] = e;
    int64_t *pol = malloc(8 * n);          /* policy: an out-edge id per vertex (-1: none) */
    double *eta = malloc(8 * n), *h = malloc(8 * n);
    int32_t *mark = malloc(4 * n), *stk = malloc(4 * n);
    for (int64_t v = 0; v < n; v++) {
        pol[v] = -1; eta[v] = -INFINITY; h[v] = 0;
        double best = -INFINITY;
        for (int64_t i = off[v]; i < off[v + 1]; i++) if (w[adj[i]] > best) { best = w[adj[i]]; pol[v] = adj[i]; }
    }
    int iter = 0;
    for (;; iter++) {
        /* value determination on the functional graph v -> t[pol[v]] */
        for (int64_t v = 0; v < n; v++) mark[v] = -1;   /* -1 unvisited, -2 done, >= 0 on the current path */
        for (int64_t v0 = 0; v0 < n; v0++) {
            if (mark[v0] != -1 || pol[v0] < 0) continue;
            int64_t sp = 0, v = v0;
            while (v >= 0 && mark[v] == -1 && pol[v] >= 0) { mark[v] = (int32_t)sp; stk[sp++] = (int32_t)v; v = t[pol[v]]; }
            if (v >= 0 && pol[v] >= 0 && mark[v] >= 0) {
                /* a new cycle: stk[mark[v]..sp) */
                int64_t c0 = mark[v];
                double sum = 0;
                for (int64_t i = c0; i < sp; i++) sum += w[pol[stk[i]]];
                double mu = sum / (double)(sp - c0);
                /* h on the cycle: h(root) = 0, h(u) = w - mu + h(next), backwards from the root */
                int64_t r = stk[c0];
                eta[r] = mu; h[r] = 0;
                for (int64_t i = sp - 1; i > c0; i--) {
                    int64_t u = stk[i], nx = t[pol[u]];
                    eta[u] = mu;
                    h[u] = w[pol[u]] - mu + (nx == r ? 0.0 : h[nx]);
                }
                for (int64_t i = c0; i < sp; i++) mark[stk[i]] = -2;
                sp = c0;
            }
            /* the tail: values from the successor, backwards */
            while (sp > 0) {
                int64_t u = stk[--sp], nx = t[pol[u]];
                eta[u] = eta[nx];
                h[u] = w[pol[u]] - eta[nx] + h[nx];
                mark[u] = -2;
            }
        }
        /* policy improvement: first the mean, then the bias */
        int64_t changed = 0;
        for (int64_t v = 0; v < n; v++) {
            if (pol[v] < 0) continue;
            int64_t best = pol[v];
            double be = eta[v], bh = h[v];
            for (int64_t i = off[v]; i < off[v + 1]; i++) {
                int64_t e = adj[i], u = t[e];
                if (eta[u] > be + 1e-12) { be = eta[u]; bh = w[e] - eta[u] + h[u]; best = e; }
            }
            if (best == pol[v]) {
                for (int64_t i = off[v]; i < off[v + 1]; i++) {
                    int64_t e = adj[i], u = t[e];
                    if (fabs(eta[u] - eta[v]) <= 1e-12) {
                        double val = w[e] - eta[v] + h[u];
                        if (val > bh + 1e-9 * (1 + fabs(bh))) { bh = val; best = e; }
                    }
                }
            }
            if (best != pol[v]) { pol[v] = best; changed++; }
        }
        if (!changed || iter > 100000) break;
    }
    /* the policy cycles above ETA + TOL */
    double mx = -INFINITY;
    for (int64_t v = 0; v < n; v++) if (pol[v] >= 0 && eta[v] > mx) mx = eta[v];
    for (int64_t v = 0; v < n; v++) mark[v] = -1;
    int64_t cnt = 0, ncyc = 0, cap = 1 << 16;
    int64_t *out = malloc(8 * cap);
    for (int64_t v0 = 0; v0 < n; v0++) {
        if (mark[v0] != -1 || pol[v0] < 0) continue;
        int64_t sp = 0, v = v0;
        while (v >= 0 && mark[v] == -1 && pol[v] >= 0) { mark[v] = (int32_t)sp; stk[sp++] = (int32_t)v; v = t[pol[v]]; }
        if (v >= 0 && pol[v] >= 0 && mark[v] >= 0 && eta[v] > ETA + TOL) {
            ncyc++;
            for (int64_t i = mark[v]; i < sp; i++) {
                if (cnt == cap) { cap *= 2; out = realloc(out, 8 * cap); }
                out[cnt++] = pol[stk[i]];
            }
        }
        for (int64_t i = 0; i < sp; i++) mark[stk[i]] = -2;
    }
    FILE *o = fopen(argv[2], "wb");
    fwrite(&cnt, 8, 1, o);
    fwrite(out, 8, cnt, o);
    fclose(o);
    if (argc > 5) {   /* the per-vertex mean and bias (for near-tight edges: w - eta(s) + h(t) - h(s) >= -delta) */
        FILE *o2 = fopen(argv[5], "wb");
        fwrite(eta, 8, n, o2); fwrite(h, 8, n, o2);
        fclose(o2);
    }
    printf("%.12g %lld %d\n", mx, (long long)ncyc, iter);
    return 0;
}

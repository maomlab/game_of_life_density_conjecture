/* K.1 of [SC]: connected pieces of the graph sources | targets of a solver graph G (G.meta, G.deg, G.dst): how many, how large, the share of the pairs present, bytes a row if vertices are listed instead of rows.
   gcc -O3 -march=haswell -o pieces csrc/marked_pieces.c; pieces G */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int32_t *p;
static inline int32_t find(int32_t x) { while (p[x] != x) { p[x] = p[p[x]]; x = p[x]; } return x; }
static int cmp(const void *a, const void *b) { int64_t x = *(int64_t *)a, y = *(int64_t *)b; return x < y ? 1 : x > y ? -1 : 0; }
int main(int n, char **a) {
    char f[4096]; int64_t meta[2]; FILE *h;
    snprintf(f, sizeof f, "%s.meta", a[1]); h = fopen(f, "rb"); if (!h || fread(meta, 8, 2, h) != 2) return 1; fclose(h);
    const int64_t nv = meta[0], N = meta[1];
    if (2 * nv >= INT32_MAX) return 2;
    uint16_t *deg = malloc(2 * nv); snprintf(f, sizeof f, "%s.deg", a[1]); h = fopen(f, "rb"); if (!h || fread(deg, 2, nv, h) != (size_t)nv) return 3; fclose(h);
    p = malloc(8 * nv); for (int64_t i = 0; i < 2 * nv; i++) p[i] = i;
    snprintf(f, sizeof f, "%s.dst", a[1]); h = fopen(f, "rb"); if (!h) return 4;
    const int64_t B = 1 << 24; int32_t *b = malloc(4 * B); int64_t have = 0, at = 0, e = 0;
    for (int64_t v = 0; v < nv; v++) {
        int32_t r = find(v);
        for (int k = 0; k < deg[v]; k++, e++) {
            if (at == have) { have = fread(b, 4, B, h); at = 0; if (!have) return 5; }
            int32_t t = find((int32_t)((b[at++] & 0x7fffffff) + nv));
            if (t != r) { if (t < r) { p[r] = t; r = t; } else p[t] = r; }
        }
    }
    if (e != N) return 6;
    int64_t *R = calloc(2 * nv, 8); int32_t *S = calloc(2 * nv, 4), *T = calloc(2 * nv, 4);
    for (int64_t v = 0; v < nv; v++) { int32_t r = find(v); S[r]++; R[r] += deg[v]; }
    for (int64_t v = nv; v < 2 * nv; v++) T[find(v)]++;
    int64_t np = 0, lone = 0; double full = 0, ws = 0, wt = 0; int64_t *q = malloc(8 * nv);
    for (int64_t r = 0; r < 2 * nv; r++) if (p[r] == r) { if (!R[r]) { lone++; continue; } q[np++] = R[r]; full += (double)S[r] * T[r]; ws += (double)R[r] * S[r]; wt += (double)R[r] * T[r]; }
    qsort(q, np, 8, cmp); int64_t c = 0, i = 0; while (2 * c < N) c += q[i++];
    printf("%s\n  %ld rows, %ld vertices (%.1f rows each); %ld pieces, %ld targets without a row in; largest piece %ld rows (%.2f %%); half of the rows in pieces of at least %ld\n", a[1], N, nv, (double)N / nv, np, lone, q[0], 100. * q[0] / N, q[i - 1]);
    double dw = 0, big[4] = {0}; for (int64_t r = 0; r < 2 * nv; r++) if (p[r] == r && R[r]) { double d = (double)R[r] / ((double)S[r] * T[r]); dw += d * R[r]; big[0] += d > .5 ? R[r] : 0; big[1] += d > .1 ? R[r] : 0; big[2] += d > .01 ? R[r] : 0; big[3] += R[r] > 1000000 ? R[r] : 0; }
    printf("  share of the pairs present in the piece of a row: mean %.1f %%; rows in pieces above 50 %%: %.1f %%, above 10 %%: %.1f %%, above 1 %%: %.1f %%; rows in pieces of more than a million rows: %.1f %%\n", 100 * dw / N, 100 * big[0] / N, 100 * big[1] / N, 100 * big[2] / N, 100 * big[3] / N);
    printf("  weighted by rows: %.0f sources, %.0f targets; %.1f %% of the pairs present; 40 bytes for a vertex (once as source, once as target, 20 each): %.2f bytes a row, 20: %.2f\n", ws / N, wt / N, 100. * N / full, 40. * nv / N, 20. * nv / N);
    return 0;
}

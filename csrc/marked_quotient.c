/* What a merge of states makes of the vertices of a graph (search/marked_coarsen.py, SPARSE_MERGE=1), 2026-12-30.  The split after the merge needs the merged vertices with their h, the rows with a multiplier
   and what every state would cost, not the other rows, so the merged graph is not built any more (6 to 9 minutes of a round on 7.5e9 rows).  A library: search/marked_graph.py shared('marked_quotient').

   images:   the keys of the images of all vertices under the state map, sorted, each once; returns their number
   collect:  for every image the smallest h and the largest number of rows of the vertices above it, and its block (letters, marks and waiting bits; turned over if the vertex lies upside down) */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
static inline uint64_t f3(uint64_t e) { return (e & 1) << 2 | (e & 2) | e >> 2; }

static void radix(uint64_t *a, int64_t n) {                       /* as in csrc/marked_orbits.c: 6 passes of 11 bits over 62-bit keys, the result is back in a */
    uint64_t *b = malloc(8 * n + 8); const int nt = omp_get_max_threads(); int64_t *cnt = malloc(8 * (size_t)nt * 2048);
    if (!b || !cnt) abort();
    for (int sh = 0; sh < 62; sh += 11) {
        memset(cnt, 0, 8 * (size_t)nt * 2048);
#pragma omp parallel num_threads(nt)
        { const int t = omp_get_thread_num(); int64_t *c = cnt + (size_t)t * 2048; for (int64_t i = n * t / nt; i < n * (t + 1) / nt; i++) c[(a[i] >> sh) & 2047]++; }
        int64_t s = 0;
        for (int d = 0; d < 2048; d++) for (int t = 0; t < nt; t++) { const int64_t x = cnt[(size_t)t * 2048 + d]; cnt[(size_t)t * 2048 + d] = s; s += x; }
#pragma omp parallel num_threads(nt)
        { const int t = omp_get_thread_num(); int64_t *c = cnt + (size_t)t * 2048; for (int64_t i = n * t / nt; i < n * (t + 1) / nt; i++) b[c[(a[i] >> sh) & 2047]++] = a[i]; }
        uint64_t *x = a; a = b; b = x;
    }
    free(b); free(cnt);
}

int64_t images(int64_t n, const uint64_t *key, int64_t K, const int64_t *to, uint64_t *out) {
    uint64_t fl[64]; for (uint64_t e = 0; e < 64; e++) fl[e] = f3(e & 7) | f3(e >> 3) << 3;
    int64_t bad = 0, m = 0;
#pragma omp parallel for schedule(static) reduction(+: bad)
    for (int64_t i = 0; i < n; i++) {
        const uint64_t k = key[i], a = k >> 56, b = k >> 50 & 63, s = k >> 25 & 0x1FFFFFF, t = k & 0x1FFFFFF;
        if ((int64_t)s >= K || (int64_t)t >= K) { bad++; out[i] = 0; continue; }
        const uint64_t x = a << 56 | b << 50 | (uint64_t)to[s] << 25 | (uint64_t)to[t], y = fl[a] << 56 | fl[b] << 50 | (uint64_t)to[t] << 25 | (uint64_t)to[s];
        out[i] = y < x ? y : x;
    }
    if (bad) return -1;
    radix(out, n);
    for (int64_t i = 0; i < n; i++) if (!i || out[i] != out[m - 1]) out[m++] = out[i];
    return m;
}

void collect(int64_t n, const int64_t *at, const uint8_t *up, const double *h, const uint16_t *deg, const uint32_t *blk, double *hm, uint16_t *dm, uint32_t *bm) {
#pragma omp parallel for schedule(static)
    for (int64_t i = 0; i < n; i++) {
        const int64_t j = at[i]; uint32_t b = blk[i];
        if (i + 16 < n) { __builtin_prefetch(hm + at[i + 16], 1); __builtin_prefetch(dm + at[i + 16], 1); __builtin_prefetch(bm + at[i + 16], 1); }
        uint64_t was = __atomic_load_n((uint64_t *)(hm + j), __ATOMIC_RELAXED), now; double x;
        memcpy(&now, h + i, 8);
        while (memcpy(&x, &was, 8), h[i] < x && !__atomic_compare_exchange_n((uint64_t *)(hm + j), &was, now, 1, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) { }
        uint16_t d = __atomic_load_n(dm + j, __ATOMIC_RELAXED);
        while (deg[i] > d && !__atomic_compare_exchange_n(dm + j, &d, deg[i], 1, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) { }
        if (up[i]) {                                        /* letters of a', a, b (two times three rows each) and marks of a', a: rows in the other order; the pairs change places */
            uint32_t c = (b << 1 & 0x80000000u) | (b >> 1 & 0x40000000u);
            for (int s = 0; s < 24; s += 3) c |= (uint32_t)f3(b >> s & 7) << s;
            b = c;
        }
        __atomic_store_n(bm + j, b, __ATOMIC_RELAXED);
    }
}

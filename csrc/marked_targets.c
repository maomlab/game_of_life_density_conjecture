/* The host side of csrc/marked_target.h: the runs of a table's vertices, and the targets of a list of rows or of all rows.  Used by search/marked_graph.py. */
#include <stdlib.h>
#include <string.h>
#include <omp.h>
#include "marked_target.h"

/* begin and end of the run (a, b, k, .) for each of the 16 K places; 0, or 1 when the keys do not rise, 2 when two runs of a state would share a place */
int target_runs(int64_t nv, const uint64_t *key, int64_t K, uint32_t *run) {
    int bad = 0;
    memset(run, 0, 128 * (size_t)K);
#pragma omp parallel for schedule(static) reduction(|: bad)
    for (int64_t i = 0; i < nv; i++) {
        const uint64_t w = key[i] >> 25; const int64_t k = (int64_t)(w & 0x1FFFFFF);
        if (i && key[i] <= key[i - 1]) bad |= 1;
        if (k >= K) { bad |= 2; continue; }
        uint32_t *r = run + 2 * (k * 16 + tg_slot((int)(w >> 31), (int)(w >> 25 & 63)));
        if (i == 0 || key[i - 1] >> 25 != w) __atomic_store_n(&r[0], (uint32_t)i, __ATOMIC_RELAXED);
        if (i == nv - 1 || key[i + 1] >> 25 != w) if (__atomic_exchange_n(&r[1], (uint32_t)(i + 1), __ATOMIC_RELAXED)) bad |= 2;
    }
    return bad;
}

/* targets of n rows: v their sources, by their bytes; the number of rows whose target is no vertex */
int64_t targets_of(const Tg *t, int64_t n, const int64_t *v, const uint8_t *by, int32_t *out) {
    int64_t miss = 0;
#pragma omp parallel for schedule(static) reduction(+: miss)
    for (int64_t i = 0; i < n; i++) { const int64_t x = tg_target(*t, t->key[v[i]], t->blk[v[i]], by[i]); out[i] = (int32_t)x; miss += x < 0; }
    return miss;
}

/* the same for all rows of the vertices v0 .. v1 - 1, first[v] the first row of v */
int64_t targets_all(const Tg *t, int64_t v0, int64_t v1, const int64_t *first, const uint8_t *c, int32_t *out) {
    int64_t miss = 0;
#pragma omp parallel for schedule(dynamic, 1024) reduction(+: miss)
    for (int64_t v = v0; v < v1; v++) for (int64_t e = first[v]; e < first[v + 1]; e++) { const int64_t x = tg_target(*t, t->key[v], t->blk[v], c[e]); out[e - first[v0]] = (int32_t)x; miss += x < 0; }
    return miss;
}

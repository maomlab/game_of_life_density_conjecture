/* Rows as lists on the card, and targets worked out there (search/marked_work.py: Listed, Full.through), 2026-12-30.
   list_near:  as near_pass in csrc/marked_near.cu, but a row of an earlier working set (also = 1) counts by its slack divided by `stays`, one with a multiplier (also = 2) always
   list_take:  these rows as (place, source, target, slack; that of also = 1 divided by stays, of also = 2: -1000)
   list_trim:  rows of such a list with slack below theta between vertices that are there: marks of their sources and targets, their number
   list_pick:  the places of these rows in the list, by words of 32
   targets_fill:  the targets of a piece of the rows (csrc/marked_target.h).  dst comes in with the source of every row, counted from the first of `key`, and the sign bit at the first row of a vertex
   build: hpc/tools/build_cuda.sh marked_lists */
#include "marked_near.cu"
#include "marked_target.h"

template <bool TAKE>
__global__ void lnear(Rows d, Near n, float stays, const double *__restrict__ h, const double *__restrict__ P, const double *__restrict__ G, uint8_t *__restrict__ out, uint8_t *__restrict__ inn,
                      int32_t *__restrict__ tiles, const int64_t *__restrict__ at, int32_t *__restrict__ k, int32_t *__restrict__ x, int32_t *__restrict__ y, float *__restrict__ sl) {
    const int lane = threadIdx.x & 31;
    const int64_t tile = (int64_t)blockIdx.x * 2 + (threadIdx.x >> 5), e0 = tile * TILE;
    if (e0 >= d.ne) return;
    int vb = d.vt[tile], found = 0;
    int64_t o = TAKE ? at[tile] : 0;
    for (int g = 0; g < TILE / 32; g++) {
        if (e0 + g * 32 >= d.ne) break;
        const int64_t e = e0 + g * 32 + lane;
        const bool on = e < d.ne;
        const int tf = on ? d.dst[e] : 0;
        const unsigned fl = __ballot_sync(0xffffffffu, tf < 0);
        const int v = vb + __popc(fl & (0xffffffffu >> (31 - lane))), t = tf & 0x7fffffff;
        vb += __popc(fl);
        float s = 1e30f;
        if (on && n.alive[v] && n.alive[t]) {
            const int also = n.also ? n.also[e] : 0;
            if (also == 2) s = -1e3f;
            else { s = -(float)residual(d, v, t, d.c[e], h, P, G); if (n.up) s += n.up[v]; if (also && s > 0) s /= stays; }
        }
        const bool ok = s < n.theta;
        const unsigned b = __ballot_sync(0xffffffffu, ok);
        if (TAKE) {
            if (ok) { const int64_t i = o + __popc(b & ((1u << lane) - 1)); k[i] = (int32_t)e; x[i] = v; y[i] = t; sl[i] = s; }
            o += __popc(b);
        } else {
            if (ok) { if (!out[v]) out[v] = 1; if (!inn[t]) inn[t] = 1; }
            found += __popc(b);
        }
    }
    if (!TAKE && lane == 0) tiles[tile] = found;
}

/* words: null, or a bit for every row that is in */
__global__ void trim(int64_t n, const int32_t *__restrict__ x, const int32_t *__restrict__ y, const float *__restrict__ sl, float theta, const uint8_t *__restrict__ alive, uint8_t *__restrict__ out,
                     uint8_t *__restrict__ inn, uint32_t *__restrict__ words, unsigned long long *__restrict__ count) {
    const int lane = threadIdx.x & 31;
    const int64_t w0 = ((int64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5;
    int found = 0;
    for (int64_t w = w0; w * 32 < n; w += (int64_t)gridDim.x * (blockDim.x >> 5)) {
        const int64_t e = w * 32 + lane;
        const bool ok = e < n && sl[e] < theta && alive[x[e]] && alive[y[e]];
        const unsigned b = __ballot_sync(0xffffffffu, ok);
        if (words) { if (lane == 0) words[w] = b; }
        else if (ok) { if (!out[x[e]]) out[x[e]] = 1; if (!inn[y[e]]) inn[y[e]] = 1; }
        found += __popc(b);
    }
    if (lane == 0) atomicAdd(count, (unsigned long long)found);
}

__global__ void fill(Tg t, int64_t n, const uint8_t *__restrict__ by, int32_t *__restrict__ dst, unsigned *__restrict__ missing) {
    int lost = 0;
    for (int64_t e = (int64_t)blockIdx.x * blockDim.x + threadIdx.x; e < n; e += (int64_t)gridDim.x * blockDim.x) {
        const int32_t s = dst[e], v = s & 0x7fffffff;
        const int64_t x = tg_target(t, t.key[v], t.blk[v], by[e]);
        if (x < 0) lost = 1; else dst[e] = (int32_t)x | (s & (int32_t)0x80000000);
    }
    if (lost) atomicAdd(missing, 1);
}

extern "C" {
int list_near(const Rows *d, const Near *n, float stays, const double *h, const double *P, const double *G, uint8_t *out, uint8_t *inn, int32_t *tiles) {
    lnear<false><<<(int)((d->ne + 2 * TILE - 1) / (2 * TILE)), 64>>>(*d, *n, stays, h, P, G, out, inn, tiles, nullptr, nullptr, nullptr, nullptr, nullptr);
    return fail(cudaGetLastError());
}
int list_take(const Rows *d, const Near *n, float stays, const double *h, const double *P, const double *G, const int64_t *at, int32_t *k, int32_t *x, int32_t *y, float *sl) {
    lnear<true><<<(int)((d->ne + 2 * TILE - 1) / (2 * TILE)), 64>>>(*d, *n, stays, h, P, G, nullptr, nullptr, nullptr, at, k, x, y, sl);
    return fail(cudaGetLastError());
}
int list_trim(int64_t n, const int32_t *x, const int32_t *y, const float *sl, float theta, const uint8_t *alive, uint8_t *out, uint8_t *inn, uint32_t *words, int64_t *count) {
    trim<<<(int)min((n + 255) / 256, (int64_t)16384), 256>>>(n, x, y, sl, theta, alive, out, inn, words, (unsigned long long *)count);
    return fail(cudaGetLastError());
}
int targets_fill(const Tg *t, int64_t n, const uint8_t *by, int32_t *dst, int32_t *missing) {
    fill<<<(int)min((n + 255) / 256, (int64_t)16384), 256>>>(*t, n, by, dst, (unsigned *)missing);
    return fail(cudaGetLastError());
}
}

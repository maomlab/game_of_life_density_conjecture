/* Rows as lists on the card, and targets worked out there (search/marked_work.py: Listed, Full.through), 2026-12-30.
   list_near:  as near_pass in csrc/marked_near.cu, but a row of an earlier working set (also = 1) counts by its slack divided by `stays`, one with a multiplier (also = 2) always
   list_take:  these rows as (place, source, target, slack; that of also = 1 divided by stays, of also = 2: -1000)
   list_trim:  rows of such a list with slack below theta between vertices that are there: marks of their sources and targets, their number
   list_pick:  the places of these rows in the list, by words of 32
   slim_pass, slim_take:  the passes over all rows with h as 32-bit numbers in units of `s`, and all that belongs to the sources only (up, out) for the vertices of the piece alone: 10 bytes of the card a
                vertex instead of 19 (h 4, q of the targets 4, two masks), so 1e9 vertices fit on 16 GB
   targets_fill:  the targets of a piece of the rows (csrc/marked_target.h).  dst comes in with the source of every row, counted from the first of `key`, and the sign bit at the first row of a vertex
   build: hpc/tools/build_cuda.sh marked_lists
   WIDE (csrc/marked_wide.cu, 2026-12-31; ROADMAP G.15): vertices have 32 bits without a sign, for tables with 2^31 of them or more.  The sign bit of a target then belongs to its number, and the flags "first row
                of its vertex" come as bits of their own, fst, a word for 32 rows.  Only slim_pass, slim_take, list_trim and targets_fill are built so: the others are for smaller tables */
#include "marked_near.cu"
#include "marked_target.h"

#ifdef WIDE
typedef uint32_t vid;
#define FST , const uint32_t *fst
#define FST_ARG , fst
#else
typedef int vid;
#define FST
#define FST_ARG
#endif

#ifndef WIDE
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

#endif

/* words: null, or a bit for every row that is in */
__global__ void trim(int64_t n, const int32_t *__restrict__ x, const int32_t *__restrict__ y, const float *__restrict__ sl, float theta, const uint8_t *__restrict__ alive, uint8_t *__restrict__ out,
                     uint8_t *__restrict__ inn, uint32_t *__restrict__ words, unsigned long long *__restrict__ count) {
    const int lane = threadIdx.x & 31;
    const int64_t w0 = ((int64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5;
    int found = 0;
    for (int64_t w = w0; w * 32 < n; w += (int64_t)gridDim.x * (blockDim.x >> 5)) {
        const int64_t e = w * 32 + lane;
        const bool ok = e < n && sl[e] < theta && alive[(vid)x[e]] && alive[(vid)y[e]];
        const unsigned b = __ballot_sync(0xffffffffu, ok);
        if (words) { if (lane == 0) words[w] = b; }
        else if (ok) { const vid a = (vid)x[e], b2 = (vid)y[e]; if (!out[a]) out[a] = 1; if (!inn[b2]) inn[b2] = 1; }
        found += __popc(b);
    }
    if (lane == 0) atomicAdd(count, (unsigned long long)found);
}

__global__ void fill(Tg t, int64_t n, const uint8_t *__restrict__ by, int32_t *__restrict__ dst, unsigned *__restrict__ missing) {
    int lost = 0;
    for (int64_t e = (int64_t)blockIdx.x * blockDim.x + threadIdx.x; e < n; e += (int64_t)gridDim.x * blockDim.x) {
#ifdef WIDE
        const uint32_t v = (uint32_t)dst[e];
        const int64_t x = tg_target(t, t.key[v], t.blk[v], by[e]);
        if (x < 0) lost = 1; else dst[e] = (int32_t)(uint32_t)x;
#else
        const int32_t s = dst[e], v = s & 0x7fffffff;
        const int64_t x = tg_target(t, t.key[v], t.blk[v], by[e]);
        if (x < 0) lost = 1; else dst[e] = (int32_t)x | (s & (int32_t)0x80000000);
#endif
    }
    if (lost) atomicAdd(missing, 1);
}

struct Fixed { const int32_t *h; double s; };

/* as residual() in csrc/marked_near.cu */
__device__ __forceinline__ double residual(const Rows &d, vid v, vid t, unsigned cf, const Fixed h, const double *__restrict__ P, const double *__restrict__ G) {
    const int c = cf & 63;
    const uint64_t key = d.key[v];
    const int ab = (int)(key >> 50);
    const uint32_t pr = d.pre[v];
    const bool su = (pr >> 30 & 1) && (cf & 64), sl = (pr >> 31) && (cf & 128), silent = su || sl;
    const int mp = (cf >> 6) & 1, mq = cf >> 7, ow = d.own[(ab << 6) | c];
    const int64_t ip = (int64_t)((key >> 25) & 0x1FFFFFF) * 64 + (silent ? c : (d.top[c] | mp << 4 | ow << 5)), iq = (int64_t)(key & 0x1FFFFFF) * 64 + (silent ? c : (d.tb[c] | mq << 4 | ow << 5));
    double r = (double)((int64_t)h.h[t] - h.h[v]) * h.s + (sl ? 0.0 : 1.0) * P[ip] + (su ? 0.0 : 1.0) * P[iq] + (silent ? 0.0 : 1.0) * G[(int64_t)(pr & 0x3FFFFFFF) * 8 + (mp | ow << 1 | mq << 2)];
    if ((d.hist || d.pair) && !silent) {
        const uint64_t hv = d.hist ? d.hist[v] : four(pr);
        const int64_t ix = d.ng + (int64_t)(uint32_t)(hv >> 32) * 8 + (c & 7), iy = d.ng + (int64_t)(uint32_t)hv * 8 + (c >> 3) + (d.pair ? (int64_t)((ab & 7) ^ (mp | ow << 1 | mq << 2)) << 18 : 0);
        r += G[ix] - G[iy];
        if (d.pair) r += G[d.ng + (1 << 21) + (int64_t)(uint32_t)(hv >> 32) * 64 + c];
    }
    return r;
}

/* MODE 0: up[v] = the largest residual of v, if it is positive, and with hist the numbers over all rows;  1: marks out, inn and the number of near rows by tiles;  2: take them.  up, out: addressed by the
   vertex, but only those of the piece are there */
template <int MODE>
__global__ void slim(Rows d, Near n, float stays, Fixed h, const double *__restrict__ P, const double *__restrict__ G, float *__restrict__ up, uint8_t *__restrict__ out, uint8_t *__restrict__ inn,
                     int32_t *__restrict__ tiles, int64_t *__restrict__ hist, float *__restrict__ tops, const int64_t *__restrict__ at, int32_t *__restrict__ k, int32_t *__restrict__ x, int32_t *__restrict__ y,
                     float *__restrict__ sl FST) {
    const int lane = threadIdx.x & 31;
    const int64_t tile = (int64_t)blockIdx.x * 2 + (threadIdx.x >> 5), e0 = tile * TILE;
    if (e0 >= d.ne) return;
    vid vb = (vid)d.vt[tile];
    int found = 0;
    int64_t o = MODE == 2 ? at[tile] : 0;
    float most = -1e30f;
    int above[16] = {0};
    for (int g = 0; g < TILE / 32; g++) {
        if (e0 + g * 32 >= d.ne) break;
        const int64_t e = e0 + g * 32 + lane;
        const bool on = e < d.ne;
#ifdef WIDE
        const vid t = on ? (vid)d.dst[e] : 0;
        const unsigned fl = fst[(e0 >> 5) + g];
#else
        const int tf = on ? d.dst[e] : 0, t = tf & 0x7fffffff;
        const unsigned fl = __ballot_sync(0xffffffffu, tf < 0);
#endif
        const vid v = vb + __popc(fl & (0xffffffffu >> (31 - lane)));
        vb += __popc(fl);
        if (MODE == 0) {
            const float r = on ? (float)residual(d, v, t, d.c[e], h, P, G) : -1e30f;
            if (r > 0) atomicMax((int *)(up + v), __float_as_int(r));
            if (hist) {
                if (r > most) most = r;
                for (int j = 0; j < n.ncuts; j++) { const unsigned b = __ballot_sync(0xffffffffu, on && r > -n.cuts[j]); above[j] += __popc(b); }
            }
            continue;
        }
        float s = 1e30f;
        if (on && n.alive[v] && n.alive[t]) {
            const int also = n.also ? n.also[e] : 0;
            if (also == 2) s = -1e3f;
            else { s = up[v] - (float)residual(d, v, t, d.c[e], h, P, G); if (also && s > 0) s /= stays; }
        }
        const bool ok = s < n.theta;
        const unsigned b = __ballot_sync(0xffffffffu, ok);
        if (MODE == 2) {
            if (ok) { const int64_t i = o + __popc(b & ((1u << lane) - 1)); k[i] = (int32_t)e; x[i] = (int32_t)v; y[i] = (int32_t)t; sl[i] = s; }
            o += __popc(b);
        } else {
            if (ok) { if (!out[v]) out[v] = 1; if (!inn[t]) inn[t] = 1; }
            found += __popc(b);
        }
    }
    if (MODE == 1 && lane == 0) tiles[tile] = found;
    if (MODE == 0 && hist) {
        for (int o2 = 16; o2; o2 >>= 1) most = fmaxf(most, __shfl_xor_sync(0xffffffffu, most, o2));
        if (lane == 0) { tops[tile] = most; for (int j = 0; j < n.ncuts; j++) if (above[j]) atomicAdd((unsigned long long *)hist + j, (unsigned long long)above[j]); }
    }
}

extern "C" {
int slim_pass(int mode, const Rows *d, const Near *n, float stays, const int32_t *h, double s, const double *P, const double *G, float *up, uint8_t *out, uint8_t *inn, int32_t *tiles, int64_t *hist, float *tops FST) {
    const int blocks = (int)((d->ne + 2 * TILE - 1) / (2 * TILE)); const Fixed f = {h, s};
    if (n->ncuts > 16) return -1;
    if (mode == 0) slim<0><<<blocks, 64>>>(*d, *n, stays, f, P, G, up, out, inn, tiles, hist, tops, nullptr, nullptr, nullptr, nullptr, nullptr FST_ARG);
    else slim<1><<<blocks, 64>>>(*d, *n, stays, f, P, G, up, out, inn, tiles, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr FST_ARG);
    return fail(cudaGetLastError());
}
int slim_take(const Rows *d, const Near *n, float stays, const int32_t *h, double s, const double *P, const double *G, float *up, const int64_t *at, int32_t *k, int32_t *x, int32_t *y, float *sl FST) {
    const Fixed f = {h, s};
    slim<2><<<(int)((d->ne + 2 * TILE - 1) / (2 * TILE)), 64>>>(*d, *n, stays, f, P, G, up, nullptr, nullptr, nullptr, nullptr, nullptr, at, k, x, y, sl FST_ARG);
    return fail(cudaGetLastError());
}
#ifndef WIDE
int list_near(const Rows *d, const Near *n, float stays, const double *h, const double *P, const double *G, uint8_t *out, uint8_t *inn, int32_t *tiles) {
    lnear<false><<<(int)((d->ne + 2 * TILE - 1) / (2 * TILE)), 64>>>(*d, *n, stays, h, P, G, out, inn, tiles, nullptr, nullptr, nullptr, nullptr, nullptr);
    return fail(cudaGetLastError());
}
int list_take(const Rows *d, const Near *n, float stays, const double *h, const double *P, const double *G, const int64_t *at, int32_t *k, int32_t *x, int32_t *y, float *sl) {
    lnear<true><<<(int)((d->ne + 2 * TILE - 1) / (2 * TILE)), 64>>>(*d, *n, stays, h, P, G, nullptr, nullptr, nullptr, at, k, x, y, sl);
    return fail(cudaGetLastError());
}
#endif
int list_trim(int64_t n, const int32_t *x, const int32_t *y, const float *sl, float theta, const uint8_t *alive, uint8_t *out, uint8_t *inn, uint32_t *words, int64_t *count) {
    trim<<<(int)min((n + 255) / 256, (int64_t)16384), 256>>>(n, x, y, sl, theta, alive, out, inn, words, (unsigned long long *)count);
    return fail(cudaGetLastError());
}
int targets_fill(const Tg *t, int64_t n, const uint8_t *by, int32_t *dst, int32_t *missing) {
    fill<<<(int)min((n + 255) / 256, (int64_t)16384), 256>>>(*t, n, by, dst, (unsigned *)missing);
    return fail(cudaGetLastError());
}
}

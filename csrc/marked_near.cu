/* Picking the nearly tight rows of a graph in a pass over all of them (search/marked_work.py: near, near_core), 2026-12-30.
   With torch every piece took a residual for each row, its source by a running sum, a list of the rows near enough and lookups on it: 20 times what the pass itself costs.  Here a row is looked at once.
   near_pass:  for the rows with slack below theta between vertices that are there: marks their sources in out and their targets in inn and counts them, by tiles if asked;
               hist: how many rows have a residual above -cuts[j], and the largest one of every tile (tops), before `up` and `also` are looked at.
   near_take:  writes these rows (place in the piece, source, target, slack) in their order, at the places that the sums of the counts by tiles give.
   up: what h rises by at every vertex next; slack is counted from the vertex's worst row.  also: a byte a row, 1: taken whatever its slack (residual 1000).
   build: hpc/tools/build_cuda.sh marked_near */
#include "marked_rows.cu"

struct Near { float theta; const float *up; const uint8_t *also, *alive; const float *cuts; int64_t ncuts; };

/* the residual of a row, as in sweep<RESID> */
__device__ __forceinline__ double residual(const Rows &d, int v, int t, unsigned cf, const double *__restrict__ h, const double *__restrict__ P, const double *__restrict__ G) {
    const int c = cf & 63;
    const uint64_t key = d.key[v];
    const int ab = (int)(key >> 50);
    const uint32_t pr = d.pre[v];
    const bool su = (pr >> 30 & 1) && (cf & 64), sl = (pr >> 31) && (cf & 128), silent = su || sl;
    const int mp = (cf >> 6) & 1, mq = cf >> 7, ow = d.own[(ab << 6) | c];
    const int64_t ip = (int64_t)((key >> 25) & 0x1FFFFFF) * 64 + (silent ? c : (d.top[c] | mp << 4 | ow << 5)), iq = (int64_t)(key & 0x1FFFFFF) * 64 + (silent ? c : (d.tb[c] | mq << 4 | ow << 5));
    double r = h[t] - h[v] + (sl ? 0.0 : 1.0) * P[ip] + (su ? 0.0 : 1.0) * P[iq] + (silent ? 0.0 : 1.0) * G[(int64_t)(pr & 0x3FFFFFFF) * 8 + (mp | ow << 1 | mq << 2)];
    if ((d.hist || d.pair) && !silent) {
        const uint64_t hv = d.hist ? d.hist[v] : four(pr);
        const int64_t ix = d.ng + (int64_t)(uint32_t)(hv >> 32) * 8 + (c & 7), iy = d.ng + (int64_t)(uint32_t)hv * 8 + (c >> 3) + (d.pair ? (int64_t)((ab & 7) ^ (mp | ow << 1 | mq << 2)) << 18 : 0);
        r += G[ix] - G[iy];
        if (d.pair) r += G[d.ng + (1 << 21) + (int64_t)(uint32_t)(hv >> 32) * 64 + c];
    }
    return r;
}

template <bool TAKE>
__global__ void near(Rows d, Near n, const double *__restrict__ h, const double *__restrict__ P, const double *__restrict__ G, uint8_t *__restrict__ out, uint8_t *__restrict__ inn, int32_t *__restrict__ tiles,
                     int64_t *__restrict__ hist, float *__restrict__ tops, const int64_t *__restrict__ at, int32_t *__restrict__ k, int32_t *__restrict__ x, int32_t *__restrict__ y, float *__restrict__ sl) {
    const int lane = threadIdx.x & 31;
    const int64_t tile = (int64_t)blockIdx.x * 2 + (threadIdx.x >> 5), e0 = tile * TILE;
    if (e0 >= d.ne) return;
    int vb = d.vt[tile], found = 0;
    int64_t o = TAKE ? at[tile] : 0;
    float most = -1e30f;
    int above[16] = {0};
    for (int g = 0; g < TILE / 32; g++) {
        if (e0 + g * 32 >= d.ne) break;
        const int64_t e = e0 + g * 32 + lane;
        const bool on = e < d.ne;
        const int tf = on ? d.dst[e] : 0;
        const unsigned fl = __ballot_sync(0xffffffffu, tf < 0);
        const int v = vb + __popc(fl & (0xffffffffu >> (31 - lane))), t = tf & 0x7fffffff;
        vb += __popc(fl);
        const bool there = on && n.alive[v] && n.alive[t];
        bool ok = false;
        float r = -1e30f;
        if (there || (on && hist)) {
            r = (float)residual(d, v, t, d.c[e], h, P, G);
            if (hist && r > most) most = r;
        }
        if (hist) for (int j = 0; j < n.ncuts; j++) { const unsigned b = __ballot_sync(0xffffffffu, on && r > -n.cuts[j]); above[j] += __popc(b); }
        if (there) {
            if (n.up) r -= n.up[v];
            if (n.also && n.also[e]) r = 1e3f;
            ok = r > -n.theta;
        }
        const unsigned b = __ballot_sync(0xffffffffu, ok);
        if (TAKE) {
            if (ok) { const int64_t i = o + __popc(b & ((1u << lane) - 1)); k[i] = (int32_t)e; x[i] = v; y[i] = t; sl[i] = -r; }
            o += __popc(b);
        } else {
            if (ok) { if (!out[v]) out[v] = 1; if (!inn[t]) inn[t] = 1; }
            found += __popc(b);
        }
    }
    if (!TAKE && lane == 0) tiles[tile] = found;
    if (!TAKE && hist) {
        for (int o2 = 16; o2; o2 >>= 1) most = fmaxf(most, __shfl_xor_sync(0xffffffffu, most, o2));
        if (lane == 0) { tops[tile] = most; for (int j = 0; j < n.ncuts; j++) if (above[j]) atomicAdd((unsigned long long *)hist + j, (unsigned long long)above[j]); }
    }
}

extern "C" {
int near_pass(const Rows *d, const Near *n, const double *h, const double *P, const double *G, uint8_t *out, uint8_t *inn, int32_t *tiles, int64_t *hist, float *tops) {
    const int64_t nt = (d->ne + TILE - 1) / TILE;
    if (n->ncuts > 16) return -1;
    near<false><<<(int)((nt + 1) / 2), 64>>>(*d, *n, h, P, G, out, inn, tiles, hist, tops, nullptr, nullptr, nullptr, nullptr, nullptr);
    return fail(cudaGetLastError());
}
int near_take(const Rows *d, const Near *n, const double *h, const double *P, const double *G, const int64_t *at, int32_t *k, int32_t *x, int32_t *y, float *sl) {
    const int64_t nt = (d->ne + TILE - 1) / TILE;
    near<true><<<(int)((nt + 1) / 2), 64>>>(*d, *n, h, P, G, nullptr, nullptr, nullptr, nullptr, nullptr, at, k, x, y, sl);
    return fail(cudaGetLastError());
}
}

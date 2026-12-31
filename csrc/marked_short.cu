/* A shortlist of the rows of a graph, on the card (search/marked_work.py: Short), 2026-12-30.
   Before every stretch of a solve h is settled and the nearly tight rows are chosen, 40 to 60 sweeps; each sent all rows through the card (31 GB on 6.2e9 rows, 5.6 s).  phi, u and Theta do not move
   meanwhile, so a row is a target and a number w (r = w + h[t] - h[v]), and only rows close to the worst one of their vertex can matter soon.  One pass picks those, the sweeps go over them, and
   another pass over all rows says whether that was enough: what is left out can make the work longer, never the result wrong.
   short_mark:  the rows that stay: the first of every vertex, those with also = 2, and if keep[v] those with slack below theta (counted from the worst row of the vertex: up), below far if also = 1; a bit for every row in words,
                their number by tiles, and over ALL rows the counts and the largest residual as in near_pass
   short_take:  target (sign bit: first row of its vertex, bit 30: also = 1, bit 29: also = 2), w and the vertex at every new tile, in order
   short_grow:  gh[v] = max(gh[v], r)
   short_near:  the rows of the shortlist between vertices that are there with slack below theta, or far if also = 1, or with also = 2: marks of their sources and targets, their number by tiles
   short_list:  these rows as (place in the shortlist, source, target, slack)
   build: hpc/tools/build_cuda.sh marked_short */
#include "marked_near.cu"

struct Short { int64_t ne; const int32_t *dst; const float *w; const int32_t *vt; };
#define ALSO 0x40000000
#define MUST 0x20000000
#define NODE 0x1fffffff

__global__ void mark(Rows d, Near n, float far, const uint8_t *__restrict__ keep, const double *__restrict__ h, const double *__restrict__ P, const double *__restrict__ G, uint32_t *__restrict__ words,
                     int32_t *__restrict__ tiles, int64_t *__restrict__ hist, float *__restrict__ tops) {
    const int lane = threadIdx.x & 31;
    const int64_t tile = (int64_t)blockIdx.x * 2 + (threadIdx.x >> 5), e0 = tile * TILE;
    if (e0 >= d.ne) return;
    int vb = d.vt[tile], found = 0;
    float most = -1e30f;
    int above[16] = {0};
    for (int g = 0; g < TILE / 32; g++) {
        if (e0 + g * 32 >= d.ne) break;
        const int64_t e = e0 + g * 32 + lane;
        const bool on = e < d.ne;
        const int tf = on ? d.dst[e] : 0;
        const unsigned fl = __ballot_sync(0xffffffffu, tf < 0);
        const int v = vb + __popc(fl & (0xffffffffu >> (31 - lane)));
        vb += __popc(fl);
        bool ok = false;
        float r = -1e30f;
        if (on) {
            const int also = n.also ? n.also[e] : 0;
            ok = tf < 0 || also == 2;
            const bool may = !keep || keep[v];
            if (hist || (!ok && may)) {
                r = (float)residual(d, v, tf & 0x7fffffff, d.c[e], h, P, G);
                if (r > most) most = r;
                ok = ok || (may && r - (n.up ? n.up[v] : 0.f) > -(also ? far : n.theta));
            }
        }
        if (hist) for (int j = 0; j < n.ncuts; j++) { const unsigned b = __ballot_sync(0xffffffffu, on && r > -n.cuts[j]); above[j] += __popc(b); }
        const unsigned b = __ballot_sync(0xffffffffu, ok);
        if (lane == 0) words[(e0 >> 5) + g] = b;
        found += __popc(b);
    }
    if (lane == 0) tiles[tile] = found;
    if (hist) {
        for (int o = 16; o; o >>= 1) most = fmaxf(most, __shfl_xor_sync(0xffffffffu, most, o));
        if (lane == 0) { tops[tile] = most; for (int j = 0; j < n.ncuts; j++) if (above[j]) atomicAdd((unsigned long long *)hist + j, (unsigned long long)above[j]); }
    }
}

__global__ void take(Rows d, const uint8_t *__restrict__ also, const double *__restrict__ h, const double *__restrict__ P, const double *__restrict__ G, const uint32_t *__restrict__ words,
                     const int64_t *__restrict__ at, int32_t *__restrict__ dst, float *__restrict__ w, int32_t *__restrict__ vt) {
    const int lane = threadIdx.x & 31;
    const int64_t tile = (int64_t)blockIdx.x * 2 + (threadIdx.x >> 5), e0 = tile * TILE;
    if (e0 >= d.ne) return;
    int vb = d.vt[tile];
    int64_t o = at[tile];
    for (int g = 0; g < TILE / 32; g++) {
        if (e0 + g * 32 >= d.ne) break;
        const int64_t e = e0 + g * 32 + lane;
        const int tf = e < d.ne ? d.dst[e] : 0;
        const unsigned fl = __ballot_sync(0xffffffffu, tf < 0), b = words[(e0 >> 5) + g];
        const int v = vb + __popc(fl & (0xffffffffu >> (31 - lane)));
        vb += __popc(fl);
        if (b >> lane & 1) {
            const int64_t i = o + __popc(b & ((1u << lane) - 1));
            const int t = tf & 0x7fffffff;
            dst[i] = tf | (also && also[e] ? (also[e] == 2 ? MUST : ALSO) : 0);
            w[i] = (float)(residual(d, v, t, d.c[e], h, P, G) - (h[t] - h[v]));
            if (i % TILE == 0) vt[i / TILE] = v - (tf < 0);
        }
        o += __popc(b);
    }
}

/* MODE 0: grow, 1: near, 2: list */
template <int MODE>
__global__ void list(Short d, Near n, float far, const double *__restrict__ h, float *__restrict__ gh, uint8_t *__restrict__ out, uint8_t *__restrict__ inn, int32_t *__restrict__ tiles, const int64_t *__restrict__ at,
                     int32_t *__restrict__ k, int32_t *__restrict__ x, int32_t *__restrict__ y, float *__restrict__ sl) {
    const int lane = threadIdx.x & 31;
    const int64_t tile = (int64_t)blockIdx.x * 2 + (threadIdx.x >> 5), e0 = tile * TILE;
    if (e0 >= d.ne) return;
    int vb = d.vt[tile], found = 0;
    int64_t o = MODE == 2 ? at[tile] : 0;
    for (int g = 0; g < TILE / 32; g++) {
        if (e0 + g * 32 >= d.ne) break;
        const int64_t e = e0 + g * 32 + lane;
        const bool on = e < d.ne;
        const int tf = on ? d.dst[e] : 0, t = tf & NODE;
        const unsigned fl = __ballot_sync(0xffffffffu, tf < 0);
        const int v = vb + __popc(fl & (0xffffffffu >> (31 - lane)));
        vb += __popc(fl);
        if (MODE == 0) {
            if (on) { const float r = (float)((double)d.w[e] + h[t] - h[v]); if (r > 0) atomicMax((int *)(gh + v), __float_as_int(r)); }
        } else {
            bool ok = false;
            float r = 0;
            if (on && n.alive[v] && n.alive[t]) { r = tf & MUST ? 1e3f : (float)((double)d.w[e] + h[t] - h[v]) - (n.up ? n.up[v] : 0.f); ok = r > -(tf & ALSO ? far : n.theta); }
            const unsigned b = __ballot_sync(0xffffffffu, ok);
            if (MODE == 2) {
                if (ok) { const int64_t i = o + __popc(b & ((1u << lane) - 1)); k[i] = (int32_t)e; x[i] = v; y[i] = t; sl[i] = -r; }
                o += __popc(b);
            } else {
                if (ok) { if (!out[v]) out[v] = 1; if (!inn[t]) inn[t] = 1; }
                found += __popc(b);
            }
        }
    }
    if (MODE == 1 && lane == 0) tiles[tile] = found;
}

#define BLOCKS(ne) (int)(((ne) + 2 * TILE - 1) / (2 * TILE)), 64
extern "C" {
int short_mark(const Rows *d, const Near *n, float far, const uint8_t *keep, const double *h, const double *P, const double *G, uint32_t *words, int32_t *tiles, int64_t *hist, float *tops) {
    if (n->ncuts > 16) return -1;
    mark<<<BLOCKS(d->ne)>>>(*d, *n, far, keep, h, P, G, words, tiles, hist, tops);
    return fail(cudaGetLastError());
}
int short_take(const Rows *d, const uint8_t *also, const double *h, const double *P, const double *G, const uint32_t *words, const int64_t *at, int32_t *dst, float *w, int32_t *vt) {
    take<<<BLOCKS(d->ne)>>>(*d, also, h, P, G, words, at, dst, w, vt);
    return fail(cudaGetLastError());
}
int short_grow(const Short *d, const double *h, float *gh) {
    const Near n = {};
    list<0><<<BLOCKS(d->ne)>>>(*d, n, 0.f, h, gh, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr);
    return fail(cudaGetLastError());
}
int short_near(const Short *d, const Near *n, float far, const double *h, uint8_t *out, uint8_t *inn, int32_t *tiles) {
    list<1><<<BLOCKS(d->ne)>>>(*d, *n, far, h, nullptr, out, inn, tiles, nullptr, nullptr, nullptr, nullptr, nullptr);
    return fail(cudaGetLastError());
}
int short_list(const Short *d, const Near *n, float far, const double *h, const int64_t *at, int32_t *k, int32_t *x, int32_t *y, float *sl) {
    list<2><<<BLOCKS(d->ne)>>>(*d, *n, far, h, nullptr, nullptr, nullptr, nullptr, at, k, x, y, sl);
    return fail(cudaGetLastError());
}
}

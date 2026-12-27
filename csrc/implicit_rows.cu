/* One sweep over the rows of the strip LP of search/strip_implicit_lp.py on a GPU, with 13 to 17 bytes a row (2026-12-26).

   A row is an edge orbit (source vertex v, letter c, target d) of csrc/implicit_orbits.c:
       h[d] - h[v] + P[16 k + TOP c] + P[16 q + TB c] + G[a, b, c]  <=  0,      v = (a, b, k, q),
   where P is phi on all (state, letter) and G[a, b, c] = f(window) - eta + chi(b) (the right-hand side moved to the left).
   Stored per row: a byte (letter, bit 7: first row of its vertex), the target, the multiplier m (unscaled), its anchor ma and the squared
   row scaling s = dr^2 (17 bytes); everything else is read from the vertex, whose number is recovered by counting the flags from the start of the
   tile of 256 rows (vt[tile] = the vertex of the last row before the tile, -1 for the first tile).
   One warp handles one tile.  The sums over the rows of a vertex and over the letters of a common (a, b) go through shared memory, the rest
   through atomics.  Multipliers are float, columns are double or float (type R of h, H the type of its accumulator).

   With d.hist (the coupling in time on 3 x w blocks, all periods; search/strip_time_words.py) a row has two more terms, Q[x block] - Q[block of F(x)]: Q is the tail of G from 2^18 on, and
   d.hist[v] holds the codes of the first w - 1 columns of both blocks (x in the high half), to which the letter c appends three bits each.

   modes: ITER   mt = max(0, m + sigma s r); accumulate mt; m = p m + q mt + w ma      (one step of reflected Halpern PDHG)
          CHECK  the same mt and accumulation, m unchanged; sums over the rows for the KKT error, with the residual rT at the point hT, PT, GT
          UPDATE m as in ITER, nothing accumulated          COMMIT m = ma = mt, nothing accumulated (a restart)
          NORMAL mt = s r, accumulated (power iteration)    ATMU   mt = m, accumulated
          VIOL   stats: sum max(r, 0)^2, max r              GROW   up[v] = max over its rows of r (>= 0), as float
          RESID  gh[row] = r, as float
   and the scaling sweeps STATINF, STATONE: x = max or sum over the row of the column scalings, times dr = sqrt(s); accumulates max or sum of
   dr per column; then s = s / x.

   build: search/strip_fast_lp.py (nvcc -O3 --shared).  All pointers are device pointers of the caller (PyTorch). */
#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>

enum { ITER = 0, CHECK = 1, UPDATE = 2, COMMIT = 3, NORMAL = 4, ATMU = 5, VIOL = 6, GROW = 7, STATINF = 8, STATONE = 9, RESID = 10 };

struct Rows {
    int64_t nv, ne;
    const uint64_t *key;
    const uint8_t *c;           /* letter | first row of its vertex << 7 */
    const int32_t *dst;
    const int32_t *vt;          /* per tile of 256 rows */
    const uint8_t *top, *tb;    /* letters of the top pair and of the bottom pair read upside down */
    float *m, *ma, *s;
    const uint64_t *hist;       /* or null */
};
struct Step { double sigma, p, q, w, eps; };      /* eps > 0: the centre LP, objective sum max(r, -eps) at eta = 0 instead of eta */

#define TILE 256

template <typename T> __device__ __forceinline__ void amax(T *p, T x);
template <> __device__ __forceinline__ void amax<float>(float *p, float x) { atomicMax((int *)p, __float_as_int(x)); }              /* x >= 0 */
template <> __device__ __forceinline__ void amax<double>(double *p, double x) { atomicMax((unsigned long long *)p, (unsigned long long)__double_as_longlong(x)); }

template <int MODE, typename R, typename H>
__global__ void sweep(Rows d, Step st, const R *__restrict__ h, const double *__restrict__ P, const double *__restrict__ G,
                      const R *__restrict__ hT, const double *__restrict__ PT, const double *__restrict__ GT,
                      H *__restrict__ gh, double *__restrict__ gP, double *__restrict__ gG, double *__restrict__ stats) {
    constexpr bool acc = MODE == ITER || MODE == CHECK || MODE == NORMAL || MODE == ATMU || MODE == STATINF || MODE == STATONE;
    constexpr bool stat = MODE == STATINF || MODE == STATONE;
    constexpr bool res = MODE != ATMU && !stat;
    __shared__ float Gs[2][64];
    __shared__ float Vs[2][32];
    const int lane = threadIdx.x & 31, wp = threadIdx.x >> 5;
    const int64_t tile = (int64_t)blockIdx.x * 2 + wp, e0 = tile * TILE;
    if (e0 >= d.ne) return;
    const int64_t ntile = (d.ne + TILE - 1) / TILE;
    int vb = d.vt[tile];
    float *gs = Gs[wp], *vs = Vs[wp];
    double S0 = 0, S1 = 0, S2 = 0, S3 = 0, S4 = 0, S5 = 0;
    /* one (a, b) for the whole tile? then its letters are summed in shared memory */
    const uint64_t ka = d.key[vb < 0 ? 0 : vb] >> 50;
    const int vlast = tile + 1 < ntile ? d.vt[tile + 1] : (int)(d.nv - 1);
    const bool one = acc && ka == (d.key[vlast] >> 50);          /* the vertices are sorted by (a, b) */
    if (acc) { gs[lane] = 0; gs[lane + 32] = 0; }
    for (int g = 0; g < TILE / 32; g++) {
        if (e0 + g * 32 >= d.ne) break;                                                /* the whole warp is past the end */
        const int64_t e = e0 + g * 32 + lane;
        const bool on = e < d.ne;
        const unsigned cf = on ? d.c[e] : 0u;
        const unsigned fl = __ballot_sync(0xffffffffu, (cf & 128u) != 0);
        const int v0 = vb + (int)(fl & 1u);                                            /* vertex of the first lane */
        const int v = vb + __popc(fl & (0xffffffffu >> (31 - lane)));
        vb += __popc(fl);
        float mt = 0;
        if (on) {
            const int c = cf & 63;
            const uint64_t key = d.key[v];
            const int ab = (int)(key >> 50);
            const int64_t ip = (int64_t)((key >> 25) & 0x1FFFFFF) * 16 + d.top[c], iq = (int64_t)(key & 0x1FFFFFF) * 16 + d.tb[c];
            const int ig = (ab << 6) | c, t = d.dst[e];
            const uint64_t hv = d.hist ? d.hist[v] : 0;
            const uint32_t ix = (1u << 18) + (uint32_t)(hv >> 32) * 8 + (c & 7), iy = (1u << 18) + (uint32_t)hv * 8 + (c >> 3);
            if (stat) {
                double x;
                if (MODE == STATINF) x = fmax(fmax((double)h[t], (double)h[v]), fmax(fmax(P[ip], P[iq]), G[ig]));
                else x = (double)h[t] + (double)h[v] + P[ip] + P[iq] + G[ig];
                if (d.hist) x = MODE == STATINF ? fmax(x, fmax(G[ix], G[iy])) : x + G[ix] + G[iy];
                mt = sqrtf(d.s[e]);
                x *= mt;
                if (x > 0) d.s[e] = (float)(d.s[e] / x);
            } else {
                double r = 0;
                if (res) r = (double)h[t] - (double)h[v] + P[ip] + P[iq] + G[ig];
                if (res && d.hist) r += G[ix] - G[iy];
                if (MODE == ITER || MODE == CHECK || MODE == UPDATE || MODE == COMMIT) {
                    const float m = d.m[e], s = d.s[e];
                    const double z = (double)m + st.sigma * (double)s * r;
                    mt = (float)(st.eps > 0 ? fmax(fmin(fmax(z + st.sigma * (double)s * st.eps, 0.0), 1.0), z) : fmax(0.0, z));
                    if (MODE == ITER || MODE == UPDATE) d.m[e] = (float)(st.p * m + st.q * mt + st.w * d.ma[e]);
                    if (MODE == COMMIT) { d.m[e] = mt; d.ma[e] = mt; }
                    if (MODE == CHECK) {
                        const double rT = (double)hT[t] - (double)hT[v] + PT[ip] + PT[iq] + GT[ig] + (d.hist ? GT[ix] - GT[iy] : 0.0), x = rT > 0 ? rT : 0;
                        const double u = (double)mt - m, w = (double)mt - d.ma[e];
                        S0 += x * x; S1 += u * u / s; S2 += w * w / s;
                        /* chi(b): stator +1, dead -1 */
                        const int b = ab & 63, live = (b >> 1) & 1, next = (b >> 4) & 1;
                        S3 += (double)mt * (live + next - 1);
                        if (st.eps > 0) { S4 += fmax(rT, -st.eps); if (mt < 1) S5 += 1.0 - (double)mt; }
                    }
                }
                if (MODE == NORMAL) mt = (float)(d.s[e] * r);
                if (MODE == ATMU) mt = d.m[e];
                if (MODE == VIOL) { if (r > S1) S1 = r; if (r > 0) S0 += r * r; }
                if (MODE == RESID) ((float *)gh)[e] = (float)r;
                if (MODE == GROW && r > 0) atomicMax((int *)(gh + v), __float_as_int((float)r));
            }
            if (acc && mt != 0) {
                if (MODE == STATINF) {
                    amax(gh + t, (H)mt); amax(gh + v, (H)mt); amax(gP + ip, (double)mt); amax(gP + iq, (double)mt); amax(gG + ig, (double)mt);
                    if (d.hist) { amax(gG + ix, (double)mt); amax(gG + iy, (double)mt); }
                } else {
                    atomicAdd(gh + t, (H)mt); atomicAdd(gP + ip, (double)mt); atomicAdd(gP + iq, (double)mt);
                    if (one) atomicAdd(gs + c, mt); else atomicAdd(gG + ig, (double)mt);
                    if (d.hist && (ix != iy || MODE == STATONE)) { atomicAdd(gG + ix, (double)mt); atomicAdd(gG + iy, MODE == STATONE ? (double)mt : -(double)mt); }
                }
            }
        }
        if (acc && MODE != STATINF) {                                                  /* the vertex' own rows: at most 32 vertices in a group */
            vs[lane] = 0;
            __syncwarp();
            if (mt != 0) atomicAdd(vs + (v - v0), mt);
            __syncwarp();
            const float x = vs[lane];
            if (x != 0) atomicAdd(gh + v0 + lane, MODE == STATONE ? (H)x : (H)(-x));
            __syncwarp();
        }
    }
    if (acc && one && MODE != STATINF) {
        __syncwarp();
        for (int j = 0; j < 2; j++) { const float x = gs[lane + 32 * j]; if (x != 0) atomicAdd(gG + (((int)ka << 6) | (lane + 32 * j)), (double)x); }
    }
    if (MODE == CHECK || MODE == VIOL) {
        if (MODE == VIOL) { amax(stats + 1, S1); if (S0 > 0) atomicAdd(stats, S0); }
        else {
            for (int o = 16; o; o >>= 1) {                                             /* sum over the warp, one atomic each */
                S0 += __shfl_xor_sync(0xffffffffu, S0, o); S1 += __shfl_xor_sync(0xffffffffu, S1, o);
                S2 += __shfl_xor_sync(0xffffffffu, S2, o); S3 += __shfl_xor_sync(0xffffffffu, S3, o);
                S4 += __shfl_xor_sync(0xffffffffu, S4, o); S5 += __shfl_xor_sync(0xffffffffu, S5, o);
            }
            if (lane == 0) { atomicAdd(stats, S0); atomicAdd(stats + 1, S1); atomicAdd(stats + 2, S2); atomicAdd(stats + 3, S3); if (st.eps > 0) { atomicAdd(stats + 4, S4); atomicAdd(stats + 5, S5); } }
        }
    }
}

/* columns: y, aty (= A^T m, scaled), their anchors, the scaling dc; eta/omega = tau */
__global__ void col_bar(int64_t n, double cost, double tau, const double *__restrict__ y, const double *__restrict__ aty, const float *__restrict__ dc, double *__restrict__ bar, int point) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x) {
        const double yt = i == 0 && cost == 0 ? 0.0 : y[i] - tau * ((i == 0 ? cost * (double)dc[0] : 0.0) + aty[i]);      /* the cost is 1 on eta, column 0 */
        bar[i] = (double)dc[i] * (point ? yt : 2 * yt - y[i]);
    }
}
__global__ void col_step(int64_t n, double cost, double tau, double p, double q, double w, double *__restrict__ y, double *__restrict__ aty, const float *__restrict__ ya, const float *__restrict__ atya,
                         const float *__restrict__ dc, const double *__restrict__ g) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x) {
        const double yt = i == 0 && cost == 0 ? 0.0 : y[i] - tau * ((i == 0 ? cost * (double)dc[0] : 0.0) + aty[i]);
        y[i] = q * yt + p * y[i] + w * ya[i];
        aty[i] = q * (double)dc[i] * g[i] + p * aty[i] + w * atya[i];
    }
}
__global__ void col_restart(int64_t n, double cost, double tau, double *__restrict__ y, double *__restrict__ aty, float *__restrict__ ya, float *__restrict__ atya, const float *__restrict__ dc, const double *__restrict__ g) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x) {
        const double yt = i == 0 && cost == 0 ? 0.0 : y[i] - tau * ((i == 0 ? cost * (double)dc[0] : 0.0) + aty[i]);
        y[i] = yt; ya[i] = (float)yt; aty[i] = (double)dc[i] * g[i]; atya[i] = (float)aty[i];
    }
}

/* phi: code[i] = 0, or +-(1 + the reduced column of the pair i = (state, letter)); mem[4 j ..] = the pairs of the reduced column j, coded the same way */
__global__ void phi_ex(int64_t n, const int32_t *__restrict__ code, const double *__restrict__ x, double *__restrict__ P) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x) {
        const int32_t c = code[i];
        P[i] = c > 0 ? x[c - 1] : c < 0 ? -x[-(int64_t)c - 1] : 0.0;
    }
}
__global__ void phi_co(int64_t n, const int32_t *__restrict__ mem, const double *__restrict__ gP, double *__restrict__ g) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x) {
        double s = 0;
        for (int t = 0; t < 4; t++) { const int32_t c = mem[4 * i + t]; if (c > 0) s += gP[c - 1]; else if (c < 0) s -= gP[-(int64_t)c - 1]; }
        g[i] = s;
    }
}

static int fail(cudaError_t e) { if (e == cudaSuccess) return 0; fprintf(stderr, "cuda: %s\n", cudaGetErrorString(e)); return (int)e; }
#define COLGRID cudaDeviceProp pr; int dv; cudaGetDevice(&dv); static int nsm = 0; if (!nsm) { cudaGetDeviceProperties(&pr, dv); nsm = pr.multiProcessorCount; } const int nb = nsm * 16;

extern "C" {
int rows_sweep(int mode, const Rows *d, const Step *st, const double *h, const double *P, const double *G, const double *hT, const double *PT, const double *GT, void *gh, double *gP, double *gG, double *stats) {
    const int64_t nt = (d->ne + TILE - 1) / TILE; const int nb = (int)((nt + 1) / 2);
    switch (mode) {
#define GO(M, H) case M: sweep<M, double, H><<<nb, 64>>>(*d, *st, h, P, G, hT, PT, GT, (H *)gh, gP, gG, stats); break;
        GO(ITER, double) GO(CHECK, double) GO(UPDATE, double) GO(COMMIT, double) GO(NORMAL, double) GO(ATMU, double) GO(VIOL, double) GO(GROW, float) GO(RESID, float) GO(STATINF, double) GO(STATONE, double)
    default: return -1;
    }
    return fail(cudaGetLastError());
}
int cols_bar(int64_t n, double cost, double tau, const double *y, const double *aty, const float *dc, double *bar, int point) { COLGRID col_bar<<<nb, 128>>>(n, cost, tau, y, aty, dc, bar, point); return fail(cudaGetLastError()); }
int cols_step(int64_t n, double cost, double tau, double p, double q, double w, double *y, double *aty, const float *ya, const float *atya, const float *dc, const double *g) { COLGRID col_step<<<nb, 128>>>(n, cost, tau, p, q, w, y, aty, ya, atya, dc, g); return fail(cudaGetLastError()); }
int cols_restart(int64_t n, double cost, double tau, double *y, double *aty, float *ya, float *atya, const float *dc, const double *g) { COLGRID col_restart<<<nb, 128>>>(n, cost, tau, y, aty, ya, atya, dc, g); return fail(cudaGetLastError()); }
int phi_expand(int64_t n, const int32_t *code, const double *x, double *P) { COLGRID phi_ex<<<nb, 128>>>(n, code, x, P); return fail(cudaGetLastError()); }
int phi_contract(int64_t n, const int32_t *mem, const double *gP, double *g) { COLGRID phi_co<<<nb, 128>>>(n, mem, gP, g); return fail(cudaGetLastError()); }
int rows_sync(void) { return fail(cudaDeviceSynchronize()); }
}

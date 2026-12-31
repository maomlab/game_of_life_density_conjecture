/* csrc/marked_rows.cu with less on the card (2026-12-30, ROADMAP 4f): 48 bytes a vertex in place of 72, and single precision for phi as the rows read it.
   What is made anew in every iteration is `real` = float: the gradient g, the extrapolated point bar and the averaged one, A^T m (its rounding is that of the multipliers, which always were float).  The iterate y stays double.
   So are the numbers of the blocks, G.  The history of a vertex for the ties on four columns is that of its block: d.hist has one entry a BLOCK here, found by the block's number in d.pre.  The bounds of the box are float.
   d.pl (2026-12-30): phi only at the places (state, letter) that the rows read, 5 to 30 % of them: P and gP hold these alone, 25 bytes a place less with what search/marked_lp.py keeps for them.
   A file of its own because running jobs use the other one.  build: hpc/tools/build_cuda.sh marked_rows_compact

   The sweep of csrc/implicit_rows.cu for strips with a third generation (csrc/marked_orbits.c; ROADMAP P.1, 2026-12-27).  Same modes, same arithmetic, 14 bytes a row: the scaling of a row is one byte b, for 2^((128 - b) / 8).  Any positive scaling is a valid one, as long as every sweep reads the same.  What differs:
   letters of a row pair have two marks (64 letters), a row's byte is c | mp << 6 | mq << 7, the first row of a vertex is flagged by the sign bit of its target, and the window term is
   G[8 pre[v] + marks of b]: pre[v] is the number of the block (x, y on a', a, b; marks of a', a) of the vertex, so G carries chi, eta, the coupling on blocks (x, y, z) and the tie
   Theta(x, y) - Theta(y, z) at once.  The tie of x and F(x) on 3 x w blocks (d.hist) has its columns in G from d.ng on.
   d.pair: the ties on four columns, also from d.ng on (search/marked_lp.py: FourTies).  First 2^21 numbers Psi: + (x on a', a, b, c; y on a', a, b) - (y on a', a, b, c; z on a', a, b), z = x xor marks; then 2^24
   numbers for (x, y) on a', a, b, c, which are odd under the mirror image.  a', a, b and the marks of a', a come from d.hist or, if that is null, from d.pre[v], which then is the block itself.
   build: search/marked_lp.py (nvcc -O3 --shared). */
#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>

enum { ITER = 0, CHECK = 1, UPDATE = 2, COMMIT = 3, NORMAL = 4, ATMU = 5, VIOL = 6, GROW = 7, STATINF = 8, STATONE = 9, RESID = 10 };

struct Rows {
    int64_t nv, ne;
    const uint64_t *key;
    const uint8_t *c;           /* letter | mp << 6 | mq << 7 */
    const int32_t *dst;         /* sign bit: first row of its vertex */
    const int32_t *vt;          /* per tile of 256 rows */
    const uint8_t *top, *tb;    /* letters of the top pair and of the bottom pair read upside down */
    float *m, *ma;
    uint8_t *s;                 /* scale() */
    const uint64_t *hist;       /* one a block, or null */
    const uint8_t *own;         /* mark of the middle cell of the window (a, b, c), 2^18 */
    const uint32_t *pre;        /* number of the block of a vertex; bit 30 / 31: its top / bottom pair can step silently (csrc/marked_orbits.c) */
    int64_t ng;                 /* first column of the tie on 3 x w blocks in G */
    int64_t pair;               /* 1: the ties on four columns */
    const ulonglong2 *pl;       /* for a state: a bit for every letter at which its phi is read, and how many places come before; null: all 64 */
};
/* where phi of a state at a letter stands in P and gP */
__device__ __forceinline__ int64_t place(const Rows &d, int64_t k, int l) {
    if (!d.pl) return k * 64 + l;
    const ulonglong2 x = d.pl[k];
    return (int64_t)x.y + __popcll(x.x & ((1ULL << l) - 1));
}
struct Step { double sigma, p, q, w, eps; };      /* eps > 0: the centre LP, objective sum max(r, -eps) at eta = 0 instead of eta */

#define TILE 256
typedef float real;
/* what a vertex knows for the ties on four columns, from its block (letters of a', a, b, marks of a', a): x on b, a, a', y on a, a', b, three bits each from the lowest; and the same with y for x and z for y,
   without z on b, whose marks come with the row */
__device__ __forceinline__ uint64_t four(uint32_t q) {
    const uint32_t xp = q >> 18 & 7, yp = q >> 21 & 7, xa = q >> 12 & 7, ya = q >> 15 & 7, xb = q >> 6 & 7, yb = q >> 9 & 7, zp = xp ^ (q >> 3 & 7), za = xa ^ (q & 7);
    return (uint64_t)(xb | xa << 3 | xp << 6 | ya << 9 | yp << 12 | yb << 15) << 32 | (yb | ya << 3 | yp << 6 | za << 9 | zp << 12);
}
__device__ __forceinline__ float scale(uint8_t b) { return exp2f(0.125f * (128 - (int)b)); }                       /* 2^16 to 2^-15.9 */
__device__ __forceinline__ uint8_t code(float s) { return (uint8_t)fminf(fmaxf(rintf(128 - 8 * log2f(s)), 0.f), 255.f); }

template <typename T> __device__ __forceinline__ void amax(T *p, T x);
template <> __device__ __forceinline__ void amax<float>(float *p, float x) { atomicMax((int *)p, __float_as_int(x)); }              /* x >= 0 */
template <> __device__ __forceinline__ void amax<double>(double *p, double x) { atomicMax((unsigned long long *)p, (unsigned long long)__double_as_longlong(x)); }

template <int MODE, typename R, typename H>
__global__ void sweep(Rows d, Step st, const R *__restrict__ h, const real *__restrict__ P, const real *__restrict__ G,
                      const R *__restrict__ hT, const real *__restrict__ PT, const real *__restrict__ GT,
                      H *__restrict__ gh, double *__restrict__ gP, double *__restrict__ gG, double *__restrict__ stats) {
    constexpr bool acc = MODE == ITER || MODE == CHECK || MODE == NORMAL || MODE == ATMU || MODE == STATINF || MODE == STATONE;
    constexpr bool stat = MODE == STATINF || MODE == STATONE;
    constexpr bool res = MODE != ATMU && !stat;
    __shared__ float Vs[2][32];
    const int lane = threadIdx.x & 31, wp = threadIdx.x >> 5;
    const int64_t tile = (int64_t)blockIdx.x * 2 + wp, e0 = tile * TILE;
    if (e0 >= d.ne) return;
    int vb = d.vt[tile];
    float *vs = Vs[wp];
    double S0 = 0, S1 = 0, S2 = 0, S3 = 0, S4 = 0, S5 = 0;
    for (int g = 0; g < TILE / 32; g++) {
        if (e0 + g * 32 >= d.ne) break;                                                /* the whole warp is past the end */
        const int64_t e = e0 + g * 32 + lane;
        const bool on = e < d.ne;
        const int tf = on ? d.dst[e] : 0;
        const unsigned fl = __ballot_sync(0xffffffffu, tf < 0);
        const int v0 = vb + (int)(fl & 1u);                                            /* vertex of the first lane */
        const int v = vb + __popc(fl & (0xffffffffu >> (31 - lane)));
        vb += __popc(fl);
        float mt = 0;
        if (on) {
            const unsigned cf = d.c[e];
            const int c = cf & 63;
            const uint64_t key = d.key[v];
            const int ab = (int)(key >> 50);
            const uint32_t pr = d.pre[v];
            const bool su = (pr >> 30 & 1) && (cf & 64), sl = (pr >> 31) && (cf & 128), silent = su || sl;      /* no window term, eta or chi; phi of the pair that steps */
            const int mp = (cf >> 6) & 1, mq = cf >> 7, ow = d.own[(ab << 6) | c];
            const int64_t ip = place(d, (key >> 25) & 0x1FFFFFF, silent ? c : (d.top[c] | mp << 4 | ow << 5)), iq = place(d, key & 0x1FFFFFF, silent ? c : (d.tb[c] | mq << 4 | ow << 5));
            const double w1 = sl ? 0.0 : 1.0, w2 = su ? 0.0 : 1.0, w3 = silent ? 0.0 : 1.0;                  /* parts of the row that are there */
            const int64_t ig = (int64_t)(pr & 0x3FFFFFFF) * 8 + (mp | ow << 1 | mq << 2);
            const int t = tf & 0x7fffffff;
            const bool tie = (d.hist || d.pair) && !silent, more = d.pair && !silent;
            const uint64_t hv = d.hist ? d.hist[pr & 0x3FFFFFFF] : d.pair ? four(pr) : 0;
            const int64_t ix = d.ng + (int64_t)(uint32_t)(hv >> 32) * 8 + (c & 7), iy = d.ng + (int64_t)(uint32_t)hv * 8 + (c >> 3) + (d.pair ? (int64_t)((ab & 7) ^ (mp | ow << 1 | mq << 2)) << 18 : 0);
            const int64_t im = d.ng + (1 << 21) + (int64_t)(uint32_t)(hv >> 32) * 64 + c;
            if (stat) {
                double x;
                if (MODE == STATINF) x = fmax(fmax((double)h[t], (double)h[v]), fmax(fmax(w1 * P[ip], w2 * P[iq]), w3 * (double)G[ig]));
                else x = (double)h[t] + (double)h[v] + w1 * P[ip] + w2 * P[iq] + w3 * (double)G[ig];
                if (tie) x = MODE == STATINF ? fmax(x, fmax((double)G[ix], (double)G[iy])) : x + (double)G[ix] + (double)G[iy];
                if (more) x = MODE == STATINF ? fmax(x, (double)G[im]) : x + (double)G[im];
                const float s = scale(d.s[e]);
                mt = sqrtf(s);
                x *= mt;
                if (x > 0) d.s[e] = code((float)(s / x));
            } else {
                double r = 0;
                if (res) r = (double)h[t] - (double)h[v] + w1 * P[ip] + w2 * P[iq] + w3 * (double)G[ig];
                if (res && tie) r += (double)G[ix] - (double)G[iy];
                if (res && more) r += (double)G[im];
                if (MODE == ITER || MODE == CHECK || MODE == UPDATE || MODE == COMMIT) {
                    const float m = d.m[e], s = scale(d.s[e]);
                    const double z = (double)m + st.sigma * (double)s * r;
                    mt = (float)(st.eps > 0 ? fmax(fmin(fmax(z + st.sigma * (double)s * st.eps, 0.0), 1.0), z) : fmax(0.0, z));
                    if (MODE == ITER || MODE == UPDATE) d.m[e] = (float)(st.p * m + st.q * mt + st.w * d.ma[e]);
                    if (MODE == COMMIT) { d.m[e] = mt; d.ma[e] = mt; }
                    if (MODE == CHECK) {
                        const double rT = (double)hT[t] - (double)hT[v] + w1 * PT[ip] + w2 * PT[iq] + w3 * (double)GT[ig] + (tie ? (double)GT[ix] - (double)GT[iy] : 0.0) + (more ? (double)GT[im] : 0.0), x = rT > 0 ? rT : 0;
                        const double u = (double)mt - m, w = (double)mt - d.ma[e];
                        S0 += x * x; S1 += u * u / s; S2 += w * w / s;
                        /* chi(b): stator +1, dead -1 */
                        const int b = ab & 63, live = (b >> 1) & 1, next = (b >> 4) & 1;
                        if (!silent) S3 += (double)mt * (live + next - 1);
                        if (st.eps > 0) { S4 += fmax(rT, -st.eps); if (mt < 1) S5 += 1.0 - (double)mt; }
                    }
                }
                if (MODE == NORMAL) mt = (float)(scale(d.s[e]) * r);
                if (MODE == ATMU) mt = d.m[e];
                if (MODE == VIOL) { if (r > S1) S1 = r; if (r > 0) S0 += r * r; }
                if (MODE == RESID) ((float *)gh)[e] = (float)r;
                if (MODE == GROW && r > 0) atomicMax((int *)(gh + v), __float_as_int((float)r));
            }
            if (acc && mt != 0) {
                if (MODE == STATINF) {
                    amax(gh + t, (H)mt); amax(gh + v, (H)mt); if (!sl) amax(gP + ip, (double)mt); if (!su) amax(gP + iq, (double)mt); if (!silent) amax(gG + ig, (double)mt);
                    if (tie) { amax(gG + ix, (double)mt); amax(gG + iy, (double)mt); }
                    if (more) amax(gG + im, (double)mt);
                } else {
                    atomicAdd(gh + t, (H)mt); if (!sl) atomicAdd(gP + ip, (double)mt); if (!su) atomicAdd(gP + iq, (double)mt);
                    if (!silent) atomicAdd(gG + ig, (double)mt);
                    if (more) atomicAdd(gG + im, (double)mt);
                    if (tie && (ix != iy || MODE == STATONE)) { atomicAdd(gG + ix, (double)mt); atomicAdd(gG + iy, MODE == STATONE ? (double)mt : -(double)mt); }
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

/* columns: y, aty (= A^T m, scaled), their anchors, the scaling dc; eta/omega = tau.  Box: the columns from o on stay between lo and hi (unscaled; null: no bounds) */
struct Box { int64_t o; const real *lo, *hi; };
__device__ __forceinline__ double boxed(const Box &b, int64_t i, double yt, float dc) {
    if (!b.lo || i < b.o) return yt;
    return fmin(fmax(yt, b.lo[i - b.o] / (double)dc), b.hi[i - b.o] / (double)dc);
}
__global__ void col_bar(int64_t n, double cost, double tau, const double *__restrict__ y, const real *__restrict__ aty, const float *__restrict__ dc, real *__restrict__ bar, int point, Box bx) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x) {
        const double yt = i == 0 && cost == 0 ? 0.0 : boxed(bx, i, y[i] - tau * ((i == 0 ? cost * (double)dc[0] : 0.0) + aty[i]), dc[i]);      /* the cost is 1 on eta, column 0 */
        bar[i] = (real)((double)dc[i] * (point ? yt : 2 * yt - y[i]));
    }
}
__global__ void col_step(int64_t n, double cost, double tau, double p, double q, double w, double *__restrict__ y, real *__restrict__ aty, const float *__restrict__ ya, const float *__restrict__ atya,
                         const float *__restrict__ dc, const real *__restrict__ g, Box bx) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x) {
        const double yt = i == 0 && cost == 0 ? 0.0 : boxed(bx, i, y[i] - tau * ((i == 0 ? cost * (double)dc[0] : 0.0) + aty[i]), dc[i]);
        y[i] = q * yt + p * y[i] + w * ya[i];
        aty[i] = (real)(q * (double)dc[i] * g[i] + p * aty[i] + w * atya[i]);
    }
}
__global__ void col_restart(int64_t n, double cost, double tau, double *__restrict__ y, real *__restrict__ aty, float *__restrict__ ya, float *__restrict__ atya, const float *__restrict__ dc, const real *__restrict__ g, Box bx) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x) {
        const double yt = i == 0 && cost == 0 ? 0.0 : boxed(bx, i, y[i] - tau * ((i == 0 ? cost * (double)dc[0] : 0.0) + aty[i]), dc[i]);
        y[i] = yt; ya[i] = (float)yt; aty[i] = (real)((double)dc[i] * g[i]); atya[i] = (float)aty[i];
    }
}

/* phi: code[i] = 0, or +-(1 + the reduced column of the pair i = (state, letter)); mem[4 j ..] = the pairs of the reduced column j, coded the same way */
__global__ void phi_ex(int64_t n, const int32_t *__restrict__ code, const real *__restrict__ x, real *__restrict__ P) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x) {
        const int32_t c = code[i];
        P[i] = c > 0 ? x[c - 1] : c < 0 ? -x[-(int64_t)c - 1] : (real)0;
    }
}
__global__ void phi_co(int64_t n, const int32_t *__restrict__ mem, const double *__restrict__ gP, real *__restrict__ g) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x) {
        double s = 0;
        for (int t = 0; t < 4; t++) { const int32_t c = mem[4 * i + t]; if (c > 0) s += gP[c - 1]; else if (c < 0) s -= gP[-(int64_t)c - 1]; }
        g[i] = (real)s;
    }
}

/* out[to] += pv / 8 * x[at] over the entries between u and the blocks, without the temporary numbers that torch makes for it (28 bytes an entry) */
template <typename X, typename O>
__global__ void tie_add(int64_t n, const int32_t *__restrict__ to, const int32_t *__restrict__ at, const int8_t *__restrict__ pv, const X *__restrict__ x, O *__restrict__ out) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x)
        if (pv[i]) atomicAdd(out + to[i], (O)(0.125 * pv[i] * (double)x[at[i]]));
}

static int fail(cudaError_t e) { if (e == cudaSuccess) return 0; fprintf(stderr, "cuda: %s\n", cudaGetErrorString(e)); return (int)e; }
#define COLGRID cudaDeviceProp pr; int dv; cudaGetDevice(&dv); static int nsm = 0; if (!nsm) { cudaGetDeviceProperties(&pr, dv); nsm = pr.multiProcessorCount; } const int nb = nsm * 16;

static Box BX = {0, nullptr, nullptr};
extern "C" {
int cols_box(int64_t o, const real *lo, const real *hi) { BX = Box{o, lo, hi}; return 0; }                     /* for all the cols_ functions that follow; null: none */
int rows_sweep(int mode, const Rows *d, const Step *st, const real *h, const real *P, const real *G, const real *hT, const real *PT, const real *GT, void *gh, double *gP, double *gG, double *stats) {
    const int64_t nt = (d->ne + TILE - 1) / TILE; const int nb = (int)((nt + 1) / 2);
    switch (mode) {
#define GO(M, H) case M: sweep<M, real, H><<<nb, 64>>>(*d, *st, h, P, G, hT, PT, GT, (H *)gh, gP, gG, stats); break;
        GO(ITER, real) GO(CHECK, real) GO(UPDATE, real) GO(COMMIT, real) GO(NORMAL, real) GO(ATMU, real) GO(VIOL, real) GO(GROW, float) GO(RESID, float) GO(STATINF, real) GO(STATONE, real)
    default: return -1;
    }
    return fail(cudaGetLastError());
}
int cols_bar(int64_t n, double cost, double tau, const double *y, const real *aty, const float *dc, real *bar, int point) { COLGRID col_bar<<<nb, 128>>>(n, cost, tau, y, aty, dc, bar, point, BX); return fail(cudaGetLastError()); }
int cols_step(int64_t n, double cost, double tau, double p, double q, double w, double *y, real *aty, const float *ya, const float *atya, const float *dc, const real *g) { COLGRID col_step<<<nb, 128>>>(n, cost, tau, p, q, w, y, aty, ya, atya, dc, g, BX); return fail(cudaGetLastError()); }
int cols_restart(int64_t n, double cost, double tau, double *y, real *aty, float *ya, float *atya, const float *dc, const real *g) { COLGRID col_restart<<<nb, 128>>>(n, cost, tau, y, aty, ya, atya, dc, g, BX); return fail(cudaGetLastError()); }
int phi_expand(int64_t n, const int32_t *code, const real *x, real *P) { COLGRID phi_ex<<<nb, 128>>>(n, code, x, P); return fail(cudaGetLastError()); }
int phi_contract(int64_t n, const int32_t *mem, const double *gP, real *g) { COLGRID phi_co<<<nb, 128>>>(n, mem, gP, g); return fail(cudaGetLastError()); }
int tie_to_blocks(int64_t n, const int32_t *to, const int32_t *at, const int8_t *pv, const real *x, double *out) { COLGRID tie_add<<<nb, 128>>>(n, to, at, pv, x, out); return fail(cudaGetLastError()); }
int tie_to_columns(int64_t n, const int32_t *to, const int32_t *at, const int8_t *pv, const double *x, real *out) { COLGRID tie_add<<<nb, 128>>>(n, to, at, pv, x, out); return fail(cudaGetLastError()); }
int rows_sync(void) { return fail(cudaDeviceSynchronize()); }
}

/* csrc/marked_rows.cu with less on the card (2026-12-30, ROADMAP 4f): 40 bytes a vertex in place of 72, about 10.7 a row in place of 14, and single precision for phi as the rows read it.
   Since 2026-12-31: (1) the multipliers of the anchor, of which a few percent are not 0, are d.abits, a bit for every row, and the values of these alone in d.ma, those of a tile from d.aat on (pack_*); (2) a column's number y
   is ya + yd, its anchor in single precision and what is missing, in single precision too: together as good as a double; (3) f + Theta - Theta on the blocks from three numbers a block (blocks_*) and not from up to six entries.
   What is made anew in every iteration is `real` = float: the gradient g, the extrapolated point bar and the averaged one, A^T m (its rounding is that of the multipliers, which always were float).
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
    const uint32_t *abits;      /* a bit for every row whose multiplier at the anchor is not 0, eight words a tile */
    const int32_t *aat;         /* where those of a tile begin in ma */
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
    int64_t ab0 = d.aat[tile];
    double S0 = 0, S1 = 0, S2 = 0, S3 = 0;
    for (int g = 0; g < TILE / 32; g++) {
        if (e0 + g * 32 >= d.ne) break;                                                /* the whole warp is past the end */
        const int64_t e = e0 + g * 32 + lane;
        const bool on = e < d.ne;
        const uint32_t aw = d.abits[tile * 8 + g];
        const float ma = (MODE == ITER || MODE == UPDATE || MODE == CHECK) && (aw >> lane & 1) ? d.ma[ab0 + __popc(aw & ((1u << lane) - 1))] : 0.f;
        ab0 += __popc(aw);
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
                    if (MODE == ITER || MODE == UPDATE) d.m[e] = (float)(st.p * m + st.q * mt + st.w * ma);
                    if (MODE == COMMIT) d.m[e] = mt;                          /* the anchor: pack_* */
                    if (MODE == CHECK) {
                        const double u = (double)mt - m, w = (double)mt - ma;                       /* what the rows violate at the averaged point: a sweep of its own (VIOL), with room for one phi and one G less */
                        S1 += u * u / s; S2 += w * w / s;
                        /* chi(b): stator +1, dead -1 */
                        const int b = ab & 63, live = (b >> 1) & 1, next = (b >> 4) & 1;
                        if (!silent) S3 += (double)mt * (live + next - 1);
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
                S1 += __shfl_xor_sync(0xffffffffu, S1, o); S2 += __shfl_xor_sync(0xffffffffu, S2, o); S3 += __shfl_xor_sync(0xffffffffu, S3, o);
            }
            if (lane == 0) { atomicAdd(stats + 1, S1); atomicAdd(stats + 2, S2); atomicAdd(stats + 3, S3); }
        }
    }
}

/* columns: y, aty (= A^T m, scaled), their anchors, the scaling dc; eta/omega = tau.  Box: the columns from o on stay between lo and hi (unscaled; null: no bounds) */
struct Box { int64_t o; const real *lo, *hi; };
__device__ __forceinline__ double boxed(const Box &b, int64_t i, double yt, float dc) {
    if (!b.lo || i < b.o) return yt;
    return fmin(fmax(yt, b.lo[i - b.o] / (double)dc), b.hi[i - b.o] / (double)dc);
}
__global__ void col_bar(int64_t n, double cost, double tau, const float *__restrict__ yd, const real *__restrict__ aty, const float *__restrict__ dc, real *__restrict__ bar, int point, const float *__restrict__ ya, Box bx) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x) {
        const double y = (double)ya[i] + yd[i], yt = i == 0 && cost == 0 ? 0.0 : boxed(bx, i, y - tau * ((i == 0 ? cost * (double)dc[0] : 0.0) + aty[i]), dc[i]);      /* the cost is 1 on eta, column 0 */
        bar[i] = (real)((double)dc[i] * (point ? yt : 2 * yt - y));
    }
}
/* p + q + w = 1, so the difference to the anchor goes on without it */
__global__ void col_step(int64_t n, double cost, double tau, double p, double q, double w, float *__restrict__ yd, real *__restrict__ aty, const float *__restrict__ ya, const float *__restrict__ atya,
                         const float *__restrict__ dc, const real *__restrict__ g, Box bx) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x) {
        const double y = (double)ya[i] + yd[i], yt = i == 0 && cost == 0 ? 0.0 : boxed(bx, i, y - tau * ((i == 0 ? cost * (double)dc[0] : 0.0) + aty[i]), dc[i]);
        yd[i] = (float)(q * (yt - ya[i]) + p * yd[i]);
        aty[i] = (real)(q * (double)dc[i] * g[i] + p * aty[i] + w * atya[i]);
    }
}
__global__ void col_restart(int64_t n, double cost, double tau, float *__restrict__ yd, real *__restrict__ aty, float *__restrict__ ya, float *__restrict__ atya, const float *__restrict__ dc, const real *__restrict__ g, Box bx) {
    for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x) {
        const double y = (double)ya[i] + yd[i], yt = i == 0 && cost == 0 ? 0.0 : boxed(bx, i, y - tau * ((i == 0 ? cost * (double)dc[0] : 0.0) + aty[i]), dc[i]);
        ya[i] = (float)yt; yd[i] = (float)(yt - (double)ya[i]); aty[i] = atya[i] = (real)((double)dc[i] * g[i]);
    }
}

/* the multipliers of the anchor: those above cut */
#define EACH for (int64_t i = threadIdx.x + (int64_t)blockIdx.x * blockDim.x; i < n; i += (int64_t)blockDim.x * gridDim.x)
__global__ void pk_bits(int64_t n, int64_t ne, const float *__restrict__ m, float cut, uint32_t *__restrict__ bits) {
    EACH { uint32_t w = 0; for (int j = 0; j < 32; j++) { const int64_t e = i * 32 + j; if (e < ne && m[e] > cut) w |= 1u << j; } bits[i] = w; }
}
__global__ void pk_count(int64_t n, const uint32_t *__restrict__ bits, int32_t *__restrict__ cnt) { EACH { int c = 0; for (int j = 0; j < 8; j++) c += __popc(bits[8 * i + j]); cnt[i] = c; } }
__global__ void pk_take(int64_t n, int64_t ne, const uint32_t *__restrict__ bits, const int32_t *__restrict__ at, float *__restrict__ m, float *__restrict__ ma) {
    EACH {
        int64_t k = at[i >> 3]; for (int64_t j = i & ~7LL; j < i; j++) k += __popc(bits[j]);
        const uint32_t w = bits[i];
        for (int j = 0; j < 32; j++) { const int64_t e = i * 32 + j; if (e >= ne) break; if (w >> j & 1) ma[k++] = m[e]; else m[e] = 0; }
    }
}

/* the blocks: f = u(q) - the mean of u over its class + Theta(i) - Theta(l), q, i = l = -1 where there is none; wt: the share of a coset in its class, in eighths; x: the columns u, then Theta (from nu on) */
struct Blocks { int64_t n, nu; const int32_t *gi, *q, *i, *l; const float *chi; const int32_t *cls; const int8_t *wt; };
__global__ void bl_mean(int64_t n, const int32_t *__restrict__ cls, const int8_t *__restrict__ wt, const real *__restrict__ x, double *__restrict__ M) { EACH atomicAdd(M + cls[i], 0.125 * wt[i] * (double)x[i]); }
__global__ void bl_out(Blocks b, double eta, double konst, const real *__restrict__ x, const double *__restrict__ M, real *__restrict__ G) {
    const int64_t n = b.n;
    EACH {
        double f = konst * b.chi[i] - eta;
        const int q = b.q[i], j = b.i[i];
        if (q >= 0) f += (double)x[q] - M[b.cls[q]];
        if (j >= 0) f += (double)x[b.nu + j] - (double)x[b.nu + b.l[i]];
        G[b.gi[i]] = (real)f;
    }
}
__global__ void bl_in(Blocks b, const double *__restrict__ gG, double *__restrict__ M, real *__restrict__ g) {
    const int64_t n = b.n;
    EACH {
        const double f = gG[b.gi[i]];
        if (f == 0) continue;
        const int q = b.q[i], j = b.i[i];
        if (q >= 0) { atomicAdd(g + q, (real)f); atomicAdd(M + b.cls[q], f); }
        if (j >= 0) { atomicAdd(g + b.nu + j, (real)f); atomicAdd(g + b.nu + b.l[i], (real)-f); }
    }
}
__global__ void bl_less(int64_t n, const int32_t *__restrict__ cls, const int8_t *__restrict__ wt, const double *__restrict__ M, real *__restrict__ g) { EACH g[i] = (real)((double)g[i] - 0.125 * wt[i] * M[cls[i]]); }
/* the ties on four columns: place pos[i] of G is +-(column |code[i]| - 1); how: 0 signed, 1 without signs, 2 the largest */
__global__ void at_out(int64_t n, const int32_t *__restrict__ pos, const int32_t *__restrict__ code, const real *__restrict__ x, real *__restrict__ G, int how) {
    EACH { const int c = code[i]; const real v = x[abs(c) - 1]; G[pos[i]] = c < 0 && !how ? -v : v; }
}
__global__ void at_in(int64_t n, const int32_t *__restrict__ pos, const int32_t *__restrict__ code, const double *__restrict__ gG, real *__restrict__ g, int how) {
    EACH {
        const int c = code[i]; const real v = (real)gG[pos[i]]; real *to = g + (abs(c) - 1);
        if (v == 0) continue;
        if (how == 2) amax(to, v); else atomicAdd(to, c < 0 && !how ? -v : v);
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

static int fail(cudaError_t e) { if (e == cudaSuccess) return 0; fprintf(stderr, "cuda: %s\n", cudaGetErrorString(e)); return (int)e; }
#define COLGRID cudaDeviceProp pr; int dv; cudaGetDevice(&dv); static int nsm = 0; if (!nsm) { cudaGetDeviceProperties(&pr, dv); nsm = pr.multiProcessorCount; } const int nb = nsm * 16;

static Box BX = {0, nullptr, nullptr};
extern "C" {
int cols_box(int64_t o, const real *lo, const real *hi) { BX = Box{o, lo, hi}; return 0; }                     /* for all the cols_ functions that follow; null: none */
int rows_sweep(int mode, const Rows *d, const Step *st, const real *h, const real *P, const real *G, const real *, const real *, const real *, void *gh, double *gP, double *gG, double *stats) {
    const int64_t nt = (d->ne + TILE - 1) / TILE; const int nb = (int)((nt + 1) / 2);
    switch (mode) {
#define GO(M, H) case M: sweep<M, real, H><<<nb, 64>>>(*d, *st, h, P, G, (H *)gh, gP, gG, stats); break;
        GO(ITER, real) GO(CHECK, real) GO(UPDATE, real) GO(COMMIT, real) GO(NORMAL, real) GO(ATMU, real) GO(VIOL, real) GO(GROW, float) GO(RESID, float) GO(STATINF, real) GO(STATONE, real)
    default: return -1;
    }
    return fail(cudaGetLastError());
}
int cols_bar(int64_t n, double cost, double tau, const float *yd, const real *aty, const float *dc, real *bar, int point, const float *ya) { COLGRID col_bar<<<nb, 128>>>(n, cost, tau, yd, aty, dc, bar, point, ya, BX); return fail(cudaGetLastError()); }
int cols_step(int64_t n, double cost, double tau, double p, double q, double w, float *yd, real *aty, const float *ya, const float *atya, const float *dc, const real *g) { COLGRID col_step<<<nb, 128>>>(n, cost, tau, p, q, w, yd, aty, ya, atya, dc, g, BX); return fail(cudaGetLastError()); }
int cols_restart(int64_t n, double cost, double tau, float *yd, real *aty, float *ya, float *atya, const float *dc, const real *g) { COLGRID col_restart<<<nb, 128>>>(n, cost, tau, yd, aty, ya, atya, dc, g, BX); return fail(cudaGetLastError()); }
int pack_bits(int64_t ne, const float *m, float cut, uint32_t *bits, int32_t *cnt) {
    COLGRID const int64_t nt = (ne + TILE - 1) / TILE;
    pk_bits<<<nb, 128>>>(nt * 8, ne, m, cut, bits); pk_count<<<nb, 128>>>(nt, bits, cnt); return fail(cudaGetLastError());
}
int pack_take(int64_t ne, const uint32_t *bits, const int32_t *at, float *m, float *ma) { COLGRID pk_take<<<nb, 128>>>((ne + TILE - 1) / TILE * 8, ne, bits, at, m, ma); return fail(cudaGetLastError()); }
/* M: a number for every class, 0 before; x and g begin with the column u number 0 */
int blocks_expand(const Blocks *b, double eta, double konst, const real *x, double *M, real *G) {
    COLGRID bl_mean<<<nb, 128>>>(b->nu, b->cls, b->wt, x, M); bl_out<<<nb, 128>>>(*b, eta, konst, x, M, G); return fail(cudaGetLastError());
}
int blocks_contract(const Blocks *b, const double *gG, double *M, real *g) { COLGRID bl_in<<<nb, 128>>>(*b, gG, M, g); bl_less<<<nb, 128>>>(b->nu, b->cls, b->wt, M, g); return fail(cudaGetLastError()); }
int places_expand(int64_t n, const int32_t *pos, const int32_t *code, const real *x, real *G, int how) { COLGRID at_out<<<nb, 128>>>(n, pos, code, x, G, how); return fail(cudaGetLastError()); }
int places_contract(int64_t n, const int32_t *pos, const int32_t *code, const double *gG, real *g, int how) { COLGRID at_in<<<nb, 128>>>(n, pos, code, gG, g, how); return fail(cudaGetLastError()); }
int phi_expand(int64_t n, const int32_t *code, const real *x, real *P) { COLGRID phi_ex<<<nb, 128>>>(n, code, x, P); return fail(cudaGetLastError()); }
int phi_contract(int64_t n, const int32_t *mem, const double *gP, real *g) { COLGRID phi_co<<<nb, 128>>>(n, mem, gP, g); return fail(cudaGetLastError()); }
int rows_sync(void) { return fail(cudaDeviceSynchronize()); }
}

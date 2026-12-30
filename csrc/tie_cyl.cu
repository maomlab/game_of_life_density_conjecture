/* The best configuration of vertical period n, of ANY length, against a fixed tie (2026-12-30, ROADMAP H.7): the longest paths of
       e = x + F(x) - 1 + Theta(x, F(x)) - Theta(F(x), F(F(x)))     summed over the n cells of a column,   minus EPS,
   in the graph whose states are the columns of x that a step still needs.  If V <- max(V, TV) settles, no configuration of vertical period n, periodic along the strip or not, has a mean of e above EPS / n.
   Whole numbers throughout, so a V that has settled proves it.
   mode 0: Theta = a function T of the 3 x 3 block of x alone: states of 4 columns (2^4n), e at the third of five columns.
   mode 1: Theta any function of the window (x, F(x)), 2^18 numbers by x | y << 9: states of 6 columns (2^6n), e at the fourth of seven.
   Block codes as in search/tie_real.py: cell (row r, column c) at bit 3 r + c.  State: columns c1 .. ck, c1 in the highest bits; a column's bit r is its cell in row r.
   build: hpc/tools/build_cuda.sh tie_cyl 70 80 90 120   (used by search/tie_cyl.py) */
#include <cuda_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
struct Cyl { int n, mode; int32_t *V; uint8_t *Y; int32_t *A, *B, *T; };
static Cyl D; static unsigned long long *CH; static int32_t *MX;
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { fprintf(stderr, "cuda: %s (line %d)\n", cudaGetErrorString(e_), __LINE__); return (int)e_ ? (int)e_ : 1; } } while (0)
#define NONE (-(1 << 30))
#define TOP (1 << 30)       /* a path of that gain counts as rising for ever: V never comes near the end of its range, where a sum would wrap and look settled (2026-12-30) */

static int lifecol(int n, int a, int b, int c) { int y = 0; for (int r = 0; r < n; r++) { int s = 0; for (int d = -1; d <= 1; d++) { const int q = (r + d + n) % n; s += (a >> q & 1) + (b >> q & 1) + (c >> q & 1); }
    const int m = b >> r & 1; s -= m; y |= (s == 3 || (m && s == 2)) << r; } return y; }
static int code(int n, int a, int b, int c, int r) { int w = 0; for (int i = 0; i < 3; i++) { const int q = (r + i - 1 + n) % n; w |= (a >> q & 1) << (3 * i) | (b >> q & 1) << (3 * i + 1) | (c >> q & 1) << (3 * i + 2); } return w; }

/* mode 0: one block of threads for (c2, c3, c4); lanes are c1, then c5 */
template <int N> __global__ void sweep0(Cyl d, int eps, unsigned long long *ch, int32_t *mx) {
    __shared__ int32_t W[128], L[128]; __shared__ int cnt;
    const int n = d.n, S = 1 << n, t = threadIdx.x; const uint32_t m = blockIdx.x + (uint32_t)blockIdx.y * gridDim.x;
    if (t < S) { W[t] = NONE; } if (!t) cnt = 0;
    __syncthreads();
    const int c2 = m >> (2 * n), c3 = m >> n & (S - 1), c4 = m & (S - 1);
    if (t < S) { const int32_t v = d.V[(uint64_t)t << (3 * n) | m]; atomicMax(&W[d.Y[(t << n | c2) << n | c3]], v); }
    __syncthreads();
    if (t < S && W[t] > NONE) { const int i = atomicAdd(&cnt, 1); L[i] = t; }
    __syncthreads();
    int32_t up = 0, now = NONE;                              /* W and L are read by all threads until the next barrier (2026-12-30: written before it, wrong from 64 threads on, n >= 6) */
    if (t < S) {
        const int y3 = d.Y[m], y4 = d.Y[(c3 << n | c4) << n | t]; const int32_t *b = d.B + ((uint64_t)(y3 << n | y4) << n); int32_t best = NONE;
        for (int i = 0; i < cnt; i++) { const int y2 = L[i], v = W[y2] - b[y2]; if (v > best) best = v; }
        best += d.A[m] - eps;
        int32_t *p = d.V + ((uint64_t)m << n | t); const int32_t old = *p;
        if (best > TOP) best = TOP; if (best > old) *p = best; up = best > old || best == TOP;
        now = best > old ? best : old;
    }
    __syncthreads();
    if (t < S) { L[t] = up; W[t] = now; }
    __syncthreads();
    if (!t) { int c = 0, w = NONE; for (int i = 0; i < S; i++) { c += L[i]; if (W[i] > w) w = W[i]; } if (c) atomicAdd(ch, (unsigned long long)c); atomicMax(mx, w); }
}

/* mode 1: one block of threads for (c2 .. c6); lanes are c1, then c7 */
__global__ void sweep1(Cyl d, int eps, unsigned long long *ch, int32_t *mx) {
    __shared__ int32_t W[64], L[64]; __shared__ int cnt;
    const int n = d.n, S = 1 << n, M = S - 1, t = threadIdx.x; const uint32_t m = blockIdx.x + (uint32_t)blockIdx.y * gridDim.x;
    if (t < S) W[t] = NONE; if (!t) cnt = 0;
    __syncthreads();
    const int c2 = m >> (4 * n), c3 = m >> (3 * n) & M, c4 = m >> (2 * n) & M, c5 = m >> n & M, c6 = m & M;
    #define Yy(a, b, c) d.Y[((a) << n | (b)) << n | (c)]
    const int y3 = Yy(c2, c3, c4), y4 = Yy(c3, c4, c5), y5 = Yy(c4, c5, c6), z4 = Yy(y3, y4, y5);
    if (t < S) { const int32_t v = d.V[(uint64_t)t << (5 * n) | m]; atomicMax(&W[Yy(Yy(t, c2, c3), y3, y4)], v); }      /* by z3, all that c1 still does */
    __syncthreads();
    if (t < S && W[t] > NONE) { const int i = atomicAdd(&cnt, 1); L[i] = t; }
    __syncthreads();
    int32_t up = 0, now = NONE;
    if (t < S) {
        int yw[8], base = ((__popc(c4) + __popc(y4) - n) << 20) - eps; const int z5 = Yy(y4, y5, Yy(c5, c6, t));
        #define CODE(a, b, c, r) ({ int w_ = 0; for (int i_ = 0; i_ < 3; i_++) { const int q_ = (r + i_ - 1 + n) % n; w_ |= ((a) >> q_ & 1) << (3 * i_) | ((b) >> q_ & 1) << (3 * i_ + 1) | ((c) >> q_ & 1) << (3 * i_ + 2); } w_; })
        for (int r = 0; r < n; r++) { yw[r] = CODE(y3, y4, y5, r); base += d.T[CODE(c3, c4, c5, r) | yw[r] << 9]; }
        int zw[8]; for (int r = 0; r < n; r++) zw[r] = CODE(0, z4, z5, r) << 9 | yw[r];
        int32_t best = NONE;
        for (int i = 0; i < cnt; i++) { const int z3 = L[i]; int v = W[z3]; for (int r = 0; r < n; r++) v -= d.T[zw[r] | CODE(z3, 0, 0, r) << 9]; if (v > best) best = v; }
        best += base;
        int32_t *p = d.V + ((uint64_t)m << n | t); const int32_t old = *p;
        if (best > TOP) best = TOP; if (best > old) *p = best; up = best > old || best == TOP;
        now = best > old ? best : old;
    }
    __syncthreads();
    if (t < S) { L[t] = up; W[t] = now; }
    __syncthreads();
    if (!t) { int c = 0, w = NONE; for (int i = 0; i < S; i++) { c += L[i]; if (W[i] > w) w = W[i]; } if (c) atomicAdd(ch, (unsigned long long)c); atomicMax(mx, w); }
}

extern "C" {
void cyl_free() { if (D.V) { cudaFree(D.V); cudaFree(D.Y); cudaFree(D.T); if (D.A) cudaFree(D.A); if (D.B) cudaFree(D.B); cudaFree(CH); cudaFree(MX); } D = Cyl{}; }
/* gives the card back: it takes one process at a time */
void cyl_leave() { cyl_free(); cudaDeviceReset(); }
/* T: 2^18 whole numbers by x | y << 9 (mode 0 reads only y = 0) */
int cyl_setup(int n, int mode, const int32_t *T) {
    cyl_free(); D.n = n; D.mode = mode; const int S = 1 << n; const uint64_t s3 = 1ULL << 3 * n, sv = 1ULL << (mode ? 6 : 4) * n;
    if (n < 3 || n > (mode ? 5 : 7)) return -1;
    uint8_t *Y = (uint8_t *)malloc(s3); int32_t *A = (int32_t *)malloc(4 * s3), *B = (int32_t *)malloc(4 * s3);
    for (int a = 0; a < S; a++) for (int b = 0; b < S; b++) for (int c = 0; c < S; c++) {
        const uint64_t i = ((uint64_t)a << n | b) << n | c; Y[i] = (uint8_t)lifecol(n, a, b, c); int t = 0; for (int r = 0; r < n; r++) t += T[code(n, a, b, c, r)];
        A[i] = t; B[((uint64_t)b << n | c) << n | a] = t; }
    if (mode == 0) for (int a = 0; a < S; a++) for (int b = 0; b < S; b++) for (int c = 0; c < S; c++) { const uint64_t i = ((uint64_t)a << n | b) << n | c; A[i] += (__builtin_popcount(b) + __builtin_popcount(Y[i]) - n) << 20; }
    CK(cudaMalloc(&D.V, 4 * sv)); CK(cudaMemset(D.V, 0, 4 * sv)); CK(cudaMalloc(&D.Y, s3)); CK(cudaMemcpy(D.Y, Y, s3, cudaMemcpyHostToDevice));
    CK(cudaMalloc(&D.T, 4 << 18)); CK(cudaMemcpy(D.T, T, 4 << 18, cudaMemcpyHostToDevice));
    if (mode == 0) { CK(cudaMalloc(&D.A, 4 * s3)); CK(cudaMemcpy(D.A, A, 4 * s3, cudaMemcpyHostToDevice)); CK(cudaMalloc(&D.B, 4 * s3)); CK(cudaMemcpy(D.B, B, 4 * s3, cudaMemcpyHostToDevice)); }
    CK(cudaMalloc(&CH, 8)); CK(cudaMalloc(&MX, 4)); free(Y); free(A); free(B); return 0;
}
/* k sweeps of V <- max(V, TV), in place; the states that rose in the last one, and the largest V */
int cyl_sweep(int k, int eps, unsigned long long *changed, int32_t *top) {
    const int n = D.n, S = 1 << n; const uint64_t nb = 1ULL << (D.mode ? 5 : 3) * n; const uint32_t gx = nb < 32768 ? (uint32_t)nb : 32768; const dim3 g(gx, (uint32_t)(nb / gx));
    for (int i = 0; i < k; i++) {
        CK(cudaMemset(CH, 0, 8)); CK(cudaMemset(MX, 0x80, 4));
        if (D.mode) sweep1<<<g, S>>>(D, eps, CH, MX); else sweep0<0><<<g, S>>>(D, eps, CH, MX);
        CK(cudaGetLastError()); CK(cudaMemcpy(changed, CH, 8, cudaMemcpyDeviceToHost)); if (!*changed) break;
    }
    CK(cudaMemcpy(top, MX, 4, cudaMemcpyDeviceToHost)); return 0;
}
int cyl_get(int32_t *V) { CK(cudaMemcpy(V, D.V, 4ULL << (D.mode ? 6 : 4) * D.n, cudaMemcpyDeviceToHost)); return 0; }
int cyl_put(const int32_t *V) { CK(cudaMemcpy(D.V, V, 4ULL << (D.mode ? 6 : 4) * D.n, cudaMemcpyHostToDevice)); return 0; }
}

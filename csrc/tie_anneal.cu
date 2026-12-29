/* csrc/tie_anneal.c on a card (2026-12-29, ROADMAP A.5): many replicas at once, for tori on which single runs on the processor no longer find the best patterns (15 x 15 and larger).
   e = x + F(x) - 1 + Theta(x, F(x)) - Theta(F(x), F(F(x))), single cells flip, E is the sum of e over the torus.  What is asked: is there a real pattern with E > 0?
   Every replica anneals from T0 to T1, again and again (ROUNDS times); START 0: random cells, 1: vertical stripes (density 1/2, E = 0) with a random part of the cells redrawn, 2: half of the replicas each.
   A replica that reaches E > POS keeps its best pattern; the host counts E again in double precision.

   usage: tie_anneal_gpu THETA ROWS COLS SWEEPS T0 T1 REPLICAS ROUNDS SEED OUT [START=2 [POS=1e-3]]     THETA: 2^18 doubles by x | y << 9; 9 <= COLS <= 52, 9 <= ROWS <= 64
   OUT (written if there is one): ROWS uint64 a pattern with E > POS.   build: nvcc -O3 -std=c++17 -o bin/tie_anneal_gpu csrc/tie_anneal.cu */
#include <cuda_runtime.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef uint64_t u64;
#define HD __host__ __device__ __forceinline__
struct Torus { int R, C; u64 full; };
HD u64 rng(u64 *s) { u64 z = (*s += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
HD u64 life(const Torus &t, u64 a, u64 b, u64 c) {
#define LF(v) ((((v) << 1) | ((v) >> (t.C - 1))) & t.full)
#define RT(v) ((((v) >> 1) | ((v) << (t.C - 1))) & t.full)
    const u64 v[8] = {LF(a), a, RT(a), LF(b), RT(b), LF(c), c, RT(c)}; u64 s0 = 0, s1 = 0, s2 = 0;
    for (int i = 0; i < 8; i++) { const u64 k0 = s0 & v[i], k1 = s1 & k0; s0 ^= v[i]; s1 ^= k0; s2 |= k1; }
    return s1 & ~s2 & (s0 | b);
}
HD u64 ext(const Torus &t, u64 a) { return a << 4 | a >> (t.C - 4) | (a & 15) << (t.C + 4); }
HD int win(u64 a, u64 b, u64 c, int col) { return (int)((a >> (col + 3) & 7) | (b >> (col + 3) & 7) << 3 | (c >> (col + 3) & 7) << 6); }
HD int pop(u64 a) {
#ifdef __CUDA_ARCH__
    return __popcll(a);
#else
    return __builtin_popcountll(a);
#endif
}
template <typename F> HD double total(const Torus &t, const F *th, const u64 *x) {
    double s = 0; const int R = t.R;
    for (int r = 0; r < R; r++) {
        u64 X[7], Y[5], Z[3];
        for (int i = 0; i < 7; i++) X[i] = x[(r + i - 3 + R) % R];
        for (int i = 0; i < 5; i++) Y[i] = life(t, X[i], X[i + 1], X[i + 2]);
        for (int i = 0; i < 3; i++) Z[i] = life(t, Y[i], Y[i + 1], Y[i + 2]);
        s += pop(X[3]) + pop(Y[2]) - t.C;
        const u64 a[3] = {ext(t, X[2]), ext(t, X[3]), ext(t, X[4])}, b[3] = {ext(t, Y[1]), ext(t, Y[2]), ext(t, Y[3])}, c[3] = {ext(t, Z[0]), ext(t, Z[1]), ext(t, Z[2])};
        for (int k = 0; k < t.C; k++) { const int p = win(a[0], a[1], a[2], k), q = win(b[0], b[1], b[2], k), w = win(c[0], c[1], c[2], k); s += (double)th[p | q << 9] - (double)th[q | w << 9]; }
    }
    return s;
}
/* the terms of E that a flip in row 4, column c can change: Theta(x, y) on 5 x 5 windows, Theta(y, z) on 7 x 7, and the live cells of y; Y are rows r - 3 .. r + 3 of F(x) (9 rows kept, 1 .. 7 used) */
__device__ __forceinline__ float around(const Torus &t, const float *__restrict__ th, const u64 *X, int c, int *live) {
    u64 Y[9], Z[9], eX[9], eY[9], eZ[9]; float s = 0; *live = 0;                      /* X: rows r - 6 .. r + 6 */
    for (int i = 0; i < 9; i++) Y[i] = life(t, X[i + 1], X[i + 2], X[i + 3]);          /* row r - 4 + i */
    for (int i = 0; i < 9; i++) Z[i] = (i == 0 || i == 8) ? 0 : life(t, Y[i - 1], Y[i], Y[i + 1]);
    for (int i = 0; i < 9; i++) { eX[i] = ext(t, X[i + 2]); eY[i] = ext(t, Y[i]); }
    Z[0] = life(t, life(t, X[0], X[1], X[2]), Y[0], Y[1]); Z[8] = life(t, Y[7], Y[8], life(t, X[10], X[11], X[12]));
    for (int i = 0; i < 9; i++) eZ[i] = ext(t, Z[i]);
    for (int i = 3; i <= 5; i++) *live += pop(Y[i]);
    for (int i = 1; i <= 7; i++) for (int j = -3; j <= 3; j++) {
        int k = c + j; if (k < 0) k += t.C; if (k >= t.C) k -= t.C;
        const int q = win(eY[i - 1], eY[i], eY[i + 1], k);
        s -= th[q | win(eZ[i - 1], eZ[i], eZ[i + 1], k) << 9];
        if (i >= 2 && i <= 6 && j >= -2 && j <= 2) s += th[win(eX[i - 1], eX[i], eX[i + 1], k) | q << 9];
    }
    return s;
}
__global__ void anneal(Torus t, const float *th, u64 *x, u64 *best, double *top, double *E, u64 *seed, int n, int steps, float T, double POS) {
    for (int i = threadIdx.x + blockIdx.x * blockDim.x; i < n; i += blockDim.x * gridDim.x) {
        u64 s = seed[i], *me = x + (size_t)i * t.R; double e = total(t, th, me), hi = top[i];
        for (int k = 0; k < steps; k++) {
            const u64 g = rng(&s); const int r = (int)((g & 0xFFFFFFFF) % t.R), c = (int)((g >> 32) % t.C); int l0, l1;
            u64 X[13]; for (int j = 0; j < 13; j++) X[j] = me[(r + j - 6 + 2 * t.R) % t.R];
            const float a = around(t, th, X, c, &l0); X[6] ^= 1ULL << c;
            const float b = around(t, th, X, c, &l1); const double d = (double)(b - a) + (l1 - l0) + ((X[6] >> c & 1) ? 1 : -1);
            if (d < 0 && expf((float)d / T) < (float)(rng(&s) >> 40) * 0x1p-24f) continue;
            e += d; me[r] = X[6];
            if (e > hi) { hi = e; if (e > POS) for (int j = 0; j < t.R; j++) best[(size_t)i * t.R + j] = me[j]; }
        }
        seed[i] = s; top[i] = hi; E[i] = e;
    }
}
static void ok(cudaError_t e) { if (e != cudaSuccess) { fprintf(stderr, "cuda: %s\n", cudaGetErrorString(e)); exit(3); } }
int main(int argc, char **argv) {
    if (argc < 11) { fprintf(stderr, "usage: tie_anneal_gpu THETA ROWS COLS SWEEPS T0 T1 REPLICAS ROUNDS SEED OUT [START]\n"); return 2; }
    std::vector<double> td(1 << 18); FILE *f = fopen(argv[1], "rb"); if (!f || fread(td.data(), 8, 1 << 18, f) != 1 << 18) return 2; fclose(f);
    std::vector<float> tf(td.begin(), td.end());
    Torus t{atoi(argv[2]), atoi(argv[3]), 0}; t.full = (1ULL << t.C) - 1; if (t.C < 9 || t.C > 52 || t.R < 9 || t.R > 64) return 2;
    const int64_t steps = atoll(argv[4]) * t.R * t.C; const double T0 = atof(argv[5]), T1 = atof(argv[6]); const int n = atoi(argv[7]), rounds = atoi(argv[8]), start = argc > 11 ? atoi(argv[11]) : 2; const double POS = argc > 12 ? atof(argv[12]) : 1e-3;
    float *th; u64 *x, *best, *seed; double *top, *E; std::vector<u64> hx((size_t)n * t.R), hs(n), hb((size_t)n * t.R); std::vector<double> ht(n), all;
    ok(cudaMalloc(&th, 4 << 18)); ok(cudaMalloc(&x, 8 * hx.size())); ok(cudaMalloc(&best, 8 * hx.size())); ok(cudaMalloc(&seed, 8 * (size_t)n)); ok(cudaMalloc(&top, 8 * (size_t)n)); ok(cudaMalloc(&E, 8 * (size_t)n));
    ok(cudaMemcpy(th, tf.data(), 4 << 18, cudaMemcpyHostToDevice));
    u64 s = strtoull(argv[9], 0, 10) * 1000003 + 17; int found = 0; double most = -1e9; long zero = 0;
    const int chunk = std::max(1, (int)(2000000 / (n / 5120 + 1) / 40)), levels = (int)std::max<int64_t>(1, steps / chunk);
    for (int q = 0; q < rounds; q++) {
        for (int i = 0; i < n; i++) {
            hs[i] = rng(&s); const bool st = start == 1 || (start == 2 && (i & 1)); const int thr = st ? (int)(rng(&s) % 300) : 200 + (int)(rng(&s) % 400);
            for (int r = 0; r < t.R; r++) { u64 v = 0; for (int c = 0; c < t.C; c++) { const u64 g = rng(&s); const bool hit = (int)(g % 1000) < thr; v |= (u64)(st ? (hit ? (g >> 32 & 1) : (u64)(c & 1)) : (u64)hit) << c; } hx[(size_t)i * t.R + r] = v; }
        }
        ok(cudaMemcpy(x, hx.data(), 8 * hx.size(), cudaMemcpyHostToDevice)); ok(cudaMemcpy(seed, hs.data(), 8 * (size_t)n, cudaMemcpyHostToDevice));
        std::fill(ht.begin(), ht.end(), -1e9); ok(cudaMemcpy(top, ht.data(), 8 * (size_t)n, cudaMemcpyHostToDevice));
        for (int l = 0; l < levels; l++) { anneal<<<(n + 127) / 128, 128>>>(t, th, x, best, top, E, seed, n, chunk, (float)(T0 * pow(T1 / T0, (double)l / levels)), POS); ok(cudaGetLastError()); ok(cudaDeviceSynchronize()); }
        ok(cudaMemcpy(ht.data(), top, 8 * (size_t)n, cudaMemcpyDeviceToHost)); ok(cudaMemcpy(hb.data(), best, 8 * hb.size(), cudaMemcpyDeviceToHost));
        for (int i = 0; i < n; i++) { most = std::max(most, ht[i]); zero += ht[i] > -1e-3;
            if (ht[i] > POS) { const double e = total(t, td.data(), &hb[(size_t)i * t.R]); if (e > POS) { if (found++ < 20000 && (f = fopen(argv[10], "ab"))) { fwrite(&hb[(size_t)i * t.R], 8, t.R, f); fclose(f); } } } }
    }
    printf("%d x %d: %ld runs of %lld flips; best mean %.7f; %ld runs reach 0; %d patterns above %g\n", t.R, t.C, (long)n * rounds, (long long)levels * chunk, most / (t.R * t.C), zero, found, POS);
    return 0;
}

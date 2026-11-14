/* Row-uniform Life configurations (every row all live or all dead) evolve by elementary CA
   rule 22 on the sequence of rows: a live row survives iff both neighbouring rows are dead, and
   a dead row is born iff exactly one neighbouring row is live.  This program samples cycles of
   rule 22 on rings of b rows (random starts, Brent cycle detection) and reports the densest
   phase seen.  usage: r22 b starts maxsteps seed */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static int b; static uint64_t M;
static inline uint64_t rol(uint64_t x) { return ((x << 1) | (x >> (b - 1))) & M; }
static inline uint64_t ror(uint64_t x) { return ((x >> 1) | (x << (b - 1))) & M; }
static inline uint64_t step(uint64_t x) {
    uint64_t u = rol(x), d = ror(x);
    return ((x & ~u & ~d) | (~x & (u ^ d))) & M;
}
static uint64_t rng = 88172645463325252ull;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
int main(int argc, char **argv) {
    b = atoi(argv[1]); long starts = atol(argv[2]); long maxsteps = atol(argv[3]);
    rng ^= strtoull(argv[4], 0, 10) * 0x9E3779B97F4A7C15ull;
    M = b == 64 ? ~0ull : ((1ull << b) - 1);
    int best = -1; uint64_t bestx = 0; long bestp = 0;
    for (long s = 0; s < starts; s++) {
        uint64_t x0 = xr() & M;
        /* Brent: find cycle length lam and a state on the cycle */
        uint64_t tort = x0, hare = step(x0); long power = 1, lam = 1, n = 0;
        while (tort != hare && n < maxsteps) {
            if (power == lam) { tort = hare; power *= 2; lam = 0; }
            hare = step(hare); lam++; n++;
        }
        if (tort != hare) continue;
        uint64_t y = hare; int mp = -1; uint64_t my = y;
        for (long k = 0; k < lam; k++) { int c = __builtin_popcountll(y); if (c > mp) { mp = c; my = y; } y = step(y); }
        if (mp > best) { best = mp; bestx = my; bestp = lam; }
    }
    printf("b=%d best_phase=%d/%d=%.4f period=%ld state=%llu\n", b, best, b, (double)best / b, bestp,
           (unsigned long long)bestx);
    return 0;
}

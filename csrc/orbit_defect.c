/* Two-step masses of the dual of search/strip_implicit_lp.py (2026-12-25), for search/strip_split.py.

   The dual mu on the folded edges is a stationary Markov chain on strips.  For every context (state s, letter g) of a row
   pair and every next letter g' this adds up M[s*16+g][g'] = the mass of "a row pair in state s reads g and then g'", over
   the top pair and the bottom pair (read upside down), exactly (no sampling): sum over edges e of mu(e) times the law of
   the next letter at the target of e.  A vertex with a nontrivial stabilizer uses the average over its symmetries.

   input: PRE.meta .key .deg .c .dst .tab .sig (csrc/implicit_orbits.c, 16 letters); MU (double, one per edge); OUT.
   output: OUT (double K*16*16, not symmetrized).  usage: orbit_defect PRE MU OUT
   With LAB instead of MU (usage: orbit_defect PRE LAB OUT count; uint8 K*16, a class 0/1/2 per context): OUT (int64 K) = the number of
   folded edges that would be added by splitting each state alone: a vertex is copied for every further class that leads into it. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
static int top_(int d) { int r = 0; for (int rr = -1; rr <= 0; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << ((rr + 1) + 2 * t); return r; }
static int bot_(int d) { int r = 0; for (int rr = 0; rr <= 1; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << (rr + 2 * t); return r; }
static int flipp(int g) { return ((g & 5) << 1) | ((g >> 1) & 5); }
static int all_periods(void) { const char *e = getenv("ALL_PERIODS"); return e && atoi(e); }   /* pairs (x, F(x)): no exchange of the generations (search/strip_time_lp.py) */
static int swapc(int d) { return all_periods() ? d : ((d & 7) << 3) | ((d >> 3) & 7); }
static int swapp(int g) { return all_periods() ? g : ((g & 3) << 2) | ((g >> 2) & 3); }
static int flip3(int x) { return ((x & 1) << 2) | (x & 2) | ((x >> 2) & 1); }
static int flipc(int d) { return flip3(d & 7) | (flip3(d >> 3) << 3); }
static void *rd(const char *pre, const char *ext, size_t *n) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s%s%s", pre, *ext ? "." : "", ext);
    FILE *f = fopen(nm, "rb"); if (!f) { fprintf(stderr, "cannot read %s\n", nm); exit(2); }
    fseek(f, 0, SEEK_END); size_t len = ftell(f); fseek(f, 0, SEEK_SET);
    void *p = malloc(len + 8); if (!p || fread(p, 1, len, f) != len) { fprintf(stderr, "short %s\n", nm); exit(2); } fclose(f);
    if (n) *n = len; return p;
}
static inline uint64_t mk(int a, int b, uint64_t k, uint64_t kk) { return ((uint64_t)a << 56) | ((uint64_t)b << 50) | (k << 25) | kk; }
int main(int argc, char **argv) {
    if (argc < 4) return 2;
    size_t len; int64_t *meta = rd(argv[1], "meta", NULL), nv = meta[0], ne = meta[1];
    uint64_t *key = rd(argv[1], "key", NULL); uint8_t *deg = rd(argv[1], "deg", NULL), *cc = rd(argv[1], "c", NULL);
    uint32_t *dst = rd(argv[1], "dst", NULL); int32_t *tab0 = rd(argv[1], "tab", &len), K = tab0[0], *TAB = tab0 + 1, *SS = rd(argv[1], "sig", NULL);
    if (len != 4 + 64 * (size_t)K) { fprintf(stderr, "16-letter tables only\n"); return 2; }
    if (argc > 4) {
        uint8_t *lab = rd(argv[2], "", &len), *m = calloc(nv, 1); int64_t bad = 0, *cost = calloc(K, 8);
        if (len != 16 * (size_t)K) { fprintf(stderr, "bad LAB\n"); return 2; }
        int64_t *of = malloc(8 * (nv + 1)); of[0] = 0; for (int64_t i = 0; i < nv; i++) of[i + 1] = of[i] + deg[i];
        int T[64], B[64], CS[64], CF[64]; for (int d = 0; d < 64; d++) { T[d] = top_(d); B[d] = flipp(bot_(d)); CS[d] = swapc(d); CF[d] = flipc(d); }
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:bad)
        for (int64_t i = 0; i < nv; i++) {
            uint64_t q = key[i]; int b = (int)((q >> 50) & 63); int64_t p = (q >> 25) & 0x1FFFFFF, r = q & 0x1FFFFFF;
            for (int64_t e = of[i]; e < of[i + 1]; e++) {
                int c = cc[e]; int64_t x = p * 16 + T[c], y = r * 16 + B[c], p2 = TAB[x], r2 = TAB[y]; uint64_t z = key[dst[e]];
                uint64_t im[4] = {mk(b, c, p2, r2), mk(CS[b], CS[c], SS[p2], SS[r2]), mk(CF[b], CF[c], r2, p2), mk(CS[CF[b]], CS[CF[c]], SS[r2], SS[p2])};
                int n = 0; uint8_t v = 0, lp = (uint8_t)(1 << lab[x]), lq = (uint8_t)(1 << lab[y]);
                for (int j = 0; j < 4; j++) if (im[j] == z) { n++; v |= (j & 2) ? lq | (lp << 3) : lp | (lq << 3); }
                if (!n) { bad++; continue; }
                if ((__atomic_load_n(&m[dst[e]], __ATOMIC_RELAXED) & v) != v) __atomic_fetch_or(&m[dst[e]], v, __ATOMIC_RELAXED);
            }
        }
        if (bad) { fprintf(stderr, "%lld edges do not match their targets\n", (long long)bad); return 2; }
        for (int64_t i = 0; i < nv; i++) {
            uint64_t q = key[i]; int x = __builtin_popcount(m[i] & 7), y = __builtin_popcount(m[i] >> 3);
            if (x > 1) cost[(q >> 25) & 0x1FFFFFF] += (x - 1) * deg[i]; if (y > 1) cost[q & 0x1FFFFFF] += (y - 1) * deg[i];
        }
        FILE *f = fopen(argv[3], "wb"); if (!f || fwrite(cost, 8, K, f) != (size_t)K || fclose(f)) return 2;
        return 0;
    }
    double *mu = rd(argv[2], "", &len); if (len != 8 * (size_t)ne) { fprintf(stderr, "bad MU\n"); return 2; }
    int64_t *off = malloc(8 * (nv + 1)); off[0] = 0; for (int64_t i = 0; i < nv; i++) off[i + 1] = off[i] + deg[i];
    int T[64], B[64], CS[64], CF[64], GS[16]; for (int d = 0; d < 64; d++) { T[d] = top_(d); B[d] = flipp(bot_(d)); CS[d] = swapc(d); CF[d] = flipc(d); }
    for (int g = 0; g < 16; g++) GS[g] = swapp(g);
    for (int d = 0; d < 64; d++) if (T[CS[d]] != GS[T[d]] || T[CF[d]] != B[d]) { fprintf(stderr, "letter maps inconsistent\n"); return 2; }
    float *L = calloc((size_t)nv * 32, 4);                          /* the next letters of p and of q at each vertex, normalized */
#pragma omp parallel for schedule(static)
    for (int64_t i = 0; i < nv; i++) {
        double x[32] = {0}, s = 0;
        for (int64_t e = off[i]; e < off[i + 1]; e++) { double m = mu[e] > 0 ? mu[e] : 0; x[T[cc[e]]] += m; x[16 + B[cc[e]]] += m; s += m; }
        if (s > 0) for (int j = 0; j < 32; j++) L[i * 32 + j] = (float)(x[j] / s);
    }
    double *M = calloc((size_t)K * 256, 8); int64_t bad = 0;
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:bad)
    for (int64_t i = 0; i < nv; i++) {
        uint64_t q = key[i]; int b = (int)((q >> 50) & 63); int64_t p = (q >> 25) & 0x1FFFFFF, r = q & 0x1FFFFFF;
        for (int64_t e = off[i]; e < off[i + 1]; e++) {
            if (!(mu[e] > 0)) continue;
            int c = cc[e]; int64_t p2 = TAB[p * 16 + T[c]], r2 = TAB[r * 16 + B[c]]; uint64_t z = key[dst[e]];
            uint64_t im[4] = {mk(b, c, p2, r2), mk(CS[b], CS[c], SS[p2], SS[r2]), mk(CF[b], CF[c], r2, p2), mk(CS[CF[b]], CS[CF[c]], SS[r2], SS[p2])};
            int n = 0; for (int j = 0; j < 4; j++) n += im[j] == z;
            if (!n) { bad++; continue; }
            const float *l = L + (size_t)dst[e] * 32; double *mp = M + (p * 16 + T[c]) * 16, *mr = M + (r * 16 + B[c]) * 16, w = mu[e] / n;
            for (int j = 0; j < 4; j++) if (im[j] == z) for (int g = 0; g < 16; g++) {
                int gr = (j & 1) ? GS[g] : g; double u = w * l[(j & 2 ? 16 : 0) + gr], v = w * l[(j & 2 ? 0 : 16) + gr];
                if (u > 0) {
#pragma omp atomic
                    mp[g] += u; }
                if (v > 0) {
#pragma omp atomic
                    mr[g] += v; }
            }
        }
    }
    if (bad) { fprintf(stderr, "%lld edges do not match their targets\n", (long long)bad); return 2; }
    FILE *f = fopen(argv[3], "wb"); if (!f || fwrite(M, 8, (size_t)K * 256, f) != (size_t)K * 256 || fclose(f)) return 2;
    return 0;
}

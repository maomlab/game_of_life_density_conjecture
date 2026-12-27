/* Sample strips from the dual of search/strip_implicit_lp.py and ask how far their row pairs extend (2026-12-25).

   The dual mu on the folded edges is a stationary Markov chain; a walk is lifted to a strip of three rows (the folding
   symmetries are undone along the walk).  The top row pair (rows -1, 0) and the bottom pair (rows 1, 0, read upside down)
   are words of 4-bit letters (bit 0 = outer row, bit 1 = inner row, + 2 for the other phase).  For k = 1..KMAX: can the
   word be continued by k further rows on the outer side so that the outer row and the first k - 1 new rows have period 2?
   A sweep over the columns keeps the set of possible (last two columns of the new rows); when it becomes empty, the
   shortest end piece that already fails is a minimal forbidden word, and the sweep starts again behind it, so the words
   counted are disjoint up to two columns.

   input: PRE.meta .key .deg .c .dst .tab .sig (csrc/implicit_orbits.c); MU (raw doubles, one per edge).
   usage: orbit_sample PRE MU SEED LEN N1 N2 ...   (Nk = number of walks used for k rows; walks are shared)
   env WORDS=file: the forbidden words, one per line: k width letters...;  DUMP=file: the strips themselves, one byte per column
   (bit rr + 1 + 3 t = the cell in row rr = -1, 0, 1 at phase t). */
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
static inline uint64_t rng(uint64_t *s) { uint64_t z = (*s += 0x9E3779B97F4A7C15ull); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull; z = (z ^ (z >> 27)) * 0x94D049BB133111EBull; return z ^ (z >> 31); }
static inline double unif(uint64_t *s) { return (rng(s) >> 11) * (1.0 / 9007199254740992.0); }
static uint8_t OK3[1 << 18];                                       /* 3 columns of (row above, row, row below) x 2 phases: the middle cell has period 2 */
static void init_ok(void) {
    for (int x = 0; x < 1 << 18; x++) {
        int ok = 1;
        for (int t = 0; t < (all_periods() ? 1 : 2); t++) {              /* all periods: only x -> F(x) */
            int n = 0, c = 0, nx = 0;
            for (int j = 0; j < 3; j++) { int col = (x >> (6 * j)) & 63; int v = (col >> (3 * t)) & 7; n += __builtin_popcount(v); if (j == 1) { c = (v >> 1) & 1; nx = (col >> (3 * (1 - t) + 1)) & 1; } }
            int life = (n == 3) || (c && n == 4); if (life != nx) ok = 0;
        }
        OK3[x] = ok;
    }
}
/* a new column: 2k bits, bits (2i, 2i+1) = row i + 1 at the two phases.  full column with the word's letter g:
   rows inner (i = -1), outer (0), new 1..k.  row value r(i) = 2 bits (phase 0, phase 1). */
static inline int rowv(int g, int col, int i) { return i == -1 ? ((g >> 1) & 1) | (((g >> 3) & 1) << 1) : i == 0 ? (g & 1) | (((g >> 2) & 1) << 1) : (col >> (2 * (i - 1))) & 3; }
static inline int tri(int g, int col, int i) {                     /* the 6-bit column (row i-1, i, i+1) at two phases, as OK3 wants it */
    int a = rowv(g, col, i - 1), b = rowv(g, col, i), c = rowv(g, col, i + 1);
    return (a & 1) | ((b & 1) << 1) | ((c & 1) << 2) | ((a >> 1) << 3) | ((b >> 1) << 4) | ((c >> 1) << 5);
}
static int extend(const uint8_t *w, int n, int k, uint8_t *A, uint8_t *B) {  /* first column where the set is empty, or n */
    int S = 1 << (2 * k); memset(A, 1, (size_t)S * S);
    static __thread uint16_t *TR = NULL; if (!TR) TR = malloc(3 * 1024 * 8 * 2);
    for (int j = 2; j < n; j++) {
        memset(B, 0, (size_t)S * S); int any = 0;
        for (int d = 0; d < 3; d++) for (int c = 0; c < S; c++) for (int i = 0; i < k; i++) TR[(d * 1024 + c) * 8 + i] = tri(w[j - 2 + d], c, i);
        for (int x = 0; x < S; x++) for (int y = 0; y < S; y++) if (A[(size_t)x * S + y]) {
            uint16_t *tx = TR + x * 8, *ty = TR + (1024 + y) * 8;
            for (int z = 0; z < S; z++) {
                uint8_t *q = &B[(size_t)y * S + z]; if (*q) continue;
                uint16_t *tz = TR + (2048 + z) * 8; int ok = 1;
                for (int i = 0; i < k && ok; i++) ok = OK3[tx[i] | (ty[i] << 6) | (tz[i] << 12)];
                if (ok) { *q = 1; any = 1; }
            }
        }
        if (!any) return j;
        uint8_t *t = A; A = B; B = t;
    }
    return n;
}
int main(int argc, char **argv) {
    if (argc < 6) return 2;
    init_ok(); size_t len; int64_t *meta = rd(argv[1], "meta", NULL), nv = meta[0], ne = meta[1];
    uint64_t *key = rd(argv[1], "key", NULL); uint8_t *deg = rd(argv[1], "deg", NULL), *cc = rd(argv[1], "c", NULL);
    uint32_t *dst = rd(argv[1], "dst", NULL); int32_t *tab0 = rd(argv[1], "tab", &len), K = tab0[0], *TAB = tab0 + 1, *SS = rd(argv[1], "sig", NULL);
    double *mu = rd(argv[2], "", &len); if (len != 8 * (size_t)ne) { fprintf(stderr, "bad MU\n"); return 2; }
    uint64_t seed = strtoull(argv[3], NULL, 10); int L = atoi(argv[4]), KM = argc - 5; int64_t N[8] = {0}, NM = 0;
    for (int k = 1; k <= KM; k++) { N[k] = atoll(argv[4 + k]); if (N[k] > NM) NM = N[k]; if (k > 1 && all_periods()) N[k] = 0; }      /* all periods: a pair with one row x beyond it goes on for ever */
    int64_t *off = malloc(8 * (nv + 1)); off[0] = 0; for (int64_t i = 0; i < nv; i++) off[i + 1] = off[i] + deg[i];
    double *cum = malloc(8 * (nv + 1)); cum[0] = 0;
    for (int64_t i = 0; i < nv; i++) { double s = 0; for (int64_t e = off[i]; e < off[i + 1]; e++) if (mu[e] > 0) s += mu[e]; cum[i + 1] = cum[i] + s; }
    int T[64], B[64], CS[64], CF[64]; for (int d = 0; d < 64; d++) { T[d] = top_(d); B[d] = flipp(bot_(d)); CS[d] = swapc(d); CF[d] = flipc(d); }
    uint8_t *W = malloc((size_t)NM * L); int64_t dead = 0, bad = 0; double chi = 0;
#pragma omp parallel for schedule(dynamic, 64) reduction(+:dead, bad, chi)
    for (int64_t n = 0; n < NM; n++) {
        uint64_t s = seed * 1000003ull + n * 7919ull + 1; rng(&s);
      again:;
        double u = unif(&s) * cum[nv]; int64_t lo = 0, hi = nv; while (hi - lo > 1) { int64_t m = (lo + hi) / 2; if (cum[m] <= u) lo = m; else hi = m; }
        int64_t i = lo; int acc = 0; uint8_t *w = W + n * L;
        for (int j = 0; j < L; j++) {
            double t = cum[i + 1] - cum[i]; if (!(t > 0)) { dead++; goto again; }
            double x = unif(&s) * t; int64_t e = off[i], last = -1;
            for (; e < off[i + 1]; e++) if (mu[e] > 0) { last = e; x -= mu[e]; if (x <= 0) break; }
            e = last; int c = cc[e], a = c; if (acc & 1) a = CS[a]; if (acc & 2) a = CF[a];
            w[j] = a;
            uint64_t q = key[i], z = key[dst[e]]; int b = (int)((q >> 50) & 63); int64_t p = (q >> 25) & 0x1FFFFFF, r = q & 0x1FFFFFF;
            int32_t p2 = TAB[p * 16 + T[c]], r2 = TAB[r * 16 + B[c]];
            uint64_t im[4] = {mk(b, c, p2, r2), mk(CS[b], CS[c], SS[p2], SS[r2]), mk(CF[b], CF[c], r2, p2), mk(CS[CF[b]], CS[CF[c]], SS[r2], SS[p2])};
            int o = (int)(rng(&s) & 3), g = -1; for (int h = 0; h < 4; h++) if (im[(h + o) & 3] == z) { g = (h + o) & 3; break; }
            if (g < 0) { bad++; g = 0; }
            acc ^= g; i = dst[e];
        }
        int64_t cs = 0; for (int j = 0; j < L; j++) { int v = ((w[j] >> 1) & 1) + ((w[j] >> 4) & 1); cs += v - 1; } chi += cs;
    }
    printf("%lld walks of %d columns; mean chi %.6f; %lld restarts, %lld unmatched steps\n", (long long)NM, L, chi / ((double)NM * L), (long long)dead, (long long)bad);
    if (getenv("DUMP")) { FILE *f = fopen(getenv("DUMP"), "wb"); if (!f || fwrite(W, L, NM, f) != (size_t)NM || fclose(f)) return 2; }
    char *wf = getenv("WORDS"); FILE *fw = wf ? fopen(wf, "w") : NULL;
    for (int k = 1; k <= KM; k++) if (N[k]) {
        int64_t hist[256] = {0}, tot = 0, hit = 0; size_t S = (size_t)1 << (4 * k);
#pragma omp parallel reduction(+:tot, hit)
        {
            uint8_t *A = malloc(S), *C = malloc(S), *w = malloc(L);
#pragma omp for schedule(dynamic, 1)
            for (int64_t n = 0; n < N[k] * 2; n++) {
                for (int j = 0; j < L; j++) { int c = W[(n / 2) * L + j]; w[j] = (n & 1) ? B[c] : T[c]; }
                int s = 0, any = 0;
                while (s < L - 2) {
                    int e = extend(w + s, L - s, k, A, C); if (e == L - s) break;
                    int end = s + e, lo = s, hi = end - 1;         /* [lo, end] fails; the largest such start (failing is monotone) */
                    while (hi - lo > 1) { int m = (lo + hi) / 2; if (extend(w + m, end + 1 - m, k, A, C) < end + 1 - m) lo = m; else hi = m; }
                    int wd = end + 1 - lo; tot++; any = 1;
#pragma omp atomic
                    hist[wd > 255 ? 255 : wd]++;
                    if (fw) {
#pragma omp critical
                        { fprintf(fw, "%d %d", k, wd); for (int j = lo; j <= end; j++) fprintf(fw, " %d", w[j]); fprintf(fw, "\n"); }
                    }
                    s = end - 1;
                }
                hit += any;
            }
        }
        double cols = 2.0 * N[k] * L; printf("k = %d rows: %lld forbidden words on %.0f columns: %.6f per column of a row pair; %.4f of the walks of %d; width:", k, (long long)tot, cols, tot / cols, hit / (2.0 * N[k]), L);
        for (int j = 0; j < 256; j++) if (hist[j]) printf(" %d: %.6f", j, hist[j] / cols); printf("\n"); fflush(stdout);
    }
    return 0;
}

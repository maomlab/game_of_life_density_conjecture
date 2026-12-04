/* Exact open strips, sparse version of open_strip.c (ROADMAP 0.1 / 1.2, 2026-12-04).

   Same problem and output as open_strip.c, but the states are generated letter by letter and kept in
   a sorted array, so the cost is proportional to the core, not to 16^(w+2).  Generation keeps a
   prefix u_0..u_j only if it extends to a band both below (rule at row i) and above (rule at row
   i-1, via the vertical flip): the frontier of the column-letter automaton (the last two column
   letters) must stay non-empty in both directions.  The result is exactly
   {u : u has a successor and a predecessor among all row pairs}; trimming, Bellman-Ford and the
   tight cycle then run on the sorted array.

   usage: open_strip_sparse WLFILE W A B [OUT]      (env MAXSWEEP, default 5000) */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t WL[1 << 18];
static int W, NC, A, B;
static int COL[16][4], BOT[64], CHI[16], FL[16];

static uint64_t *S; static size_t NS, CAP;   /* sorted states */
static uint8_t *alive;                        /* per index */
static int32_t *P;

static int flipd(int d) { return (d & 0x12) | ((d & 1) << 2) | ((d >> 2) & 1) | ((d & 8) << 2) | ((d >> 2) & 8); }
static uint64_t flipu(uint64_t u) {
    uint64_t v = 0;
    for (int j = 0; j < NC; j++) v |= (uint64_t)FL[(u >> (4 * j)) & 15] << (4 * j);
    return v;
}
static int weight(uint64_t u) { int s = 0; for (int j = 1; j <= W; j++) s += CHI[(u >> (4 * j)) & 15]; return s; }

static long find(uint64_t v) {
    size_t lo = 0, hi = NS;
    while (lo < hi) { size_t m = (lo + hi) >> 1; if (S[m] < v) lo = m + 1; else hi = m; }
    return (lo < NS && S[lo] == v) ? (long)lo : -1;
}

/* ---- generation: frontier = set of (d_{j-1}, d_j) as a list of pairs ---- */
typedef struct { int n; uint16_t f[64]; } Front;   /* f = d_prev << 6 | d */

static void ext(const Front *in, int j, int letter, Front *out) {
    out->n = 0;
    for (int x = 0; x < 4; x++) {
        int d = COL[letter][x];
        if (j == 0) { out->f[out->n++] = (uint16_t)d; continue; }
        for (int k = 0; k < in->n; k++) {
            int prev = in->f[k] & 63, pp = in->f[k] >> 6;
            if (j >= 2 && !WL[(pp << 12) | (prev << 6) | d]) continue;
            uint16_t key = (uint16_t)((prev << 6) | d);
            int dup = 0;
            for (int t = 0; t < out->n; t++) if (out->f[t] == key) { dup = 1; break; }
            if (!dup) out->f[out->n++] = key;
        }
    }
}

static void push(uint64_t u) {
    if (NS == CAP) { CAP = CAP ? 2 * CAP : 1 << 20; S = realloc(S, CAP * sizeof(uint64_t)); }
    S[NS++] = u;
}

static void gen(int j, uint64_t u, const Front *fd, const Front *fu) {
    if (j == NC) { push(u); return; }
    for (int a = 0; a < 16; a++) {
        Front nd, nu;
        ext(fd, j, a, &nd); if (!nd.n) continue;
        ext(fu, j, FL[a], &nu); if (!nu.n) continue;
        gen(j + 1, u | ((uint64_t)a << (4 * j)), &nd, &nu);
    }
}

/* ---- successor enumeration ---- */
static int top_[24], d_[24];
static int mode, found; static long tgt; static int32_t cur; static long long nchg;
static uint8_t *member;   /* which indices count as present */

static int visit(uint64_t v) {
    long i = find(v);
    if (i < 0 || !member[i]) return 0;
    if (mode == 0) { found = 1; return 1; }
    if (mode == 1) { if (cur > P[i]) { P[i] = cur; nchg++; } return 0; }
    if (cur == P[i]) { found = 1; tgt = i; return 1; }
    return 0;
}
static int rec(int j, uint64_t v) {
    if (j == NC) return visit(v);
    for (int x = 0; x < 4; x++) {
        int d = COL[top_[j]][x];
        d_[j] = d;
        if (j >= 2 && !WL[(d_[j - 2] << 12) | (d_[j - 1] << 6) | d]) continue;
        if (rec(j + 1, v | ((uint64_t)BOT[d] << (4 * j)))) return 1;
    }
    return 0;
}
static void load(uint64_t u) { for (int j = 0; j < NC; j++) top_[j] = (u >> (4 * j)) & 15; }
static int has_succ(uint64_t u) { load(u); mode = 0; found = 0; rec(0, 0); return found; }

static int cmpu(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: open_strip_sparse WLFILE W A B [OUT]\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(WL, 1, sizeof WL, f) != sizeof WL) { fprintf(stderr, "bad WL\n"); return 2; }
    fclose(f);
    W = atoi(argv[2]); A = atoi(argv[3]); B = atoi(argv[4]); NC = W + 2;
    if (NC > 16) { fprintf(stderr, "w <= 14\n"); return 2; }
    int maxsweep = getenv("MAXSWEEP") ? atoi(getenv("MAXSWEEP")) : 5000;
    for (int p = 0; p < 16; p++) {
        for (int x = 0; x < 4; x++)
            COL[p][x] = (p & 1) | (p & 2) | ((x & 1) << 2) | (((p >> 2) & 1) << 3) | (((p >> 3) & 1) << 4) | (((x >> 1) & 1) << 5);
        int a = (p >> 1) & 1, b = (p >> 3) & 1;
        CHI[p] = (a && b) ? 1 : (!a && !b) ? -1 : 0;
        FL[p] = ((p & 1) << 1) | ((p >> 1) & 1) | ((p & 4) << 1) | ((p >> 1) & 4);
    }
    for (int d = 0; d < 64; d++)
        BOT[d] = ((d >> 1) & 1) | (((d >> 2) & 1) << 1) | (((d >> 4) & 1) << 2) | (((d >> 5) & 1) << 3);
    for (int c = 0; c < (1 << 18); c++) {
        int l = c >> 12, m = (c >> 6) & 63, r = c & 63;
        if (WL[c] != WL[(flipd(l) << 12) | (flipd(m) << 6) | flipd(r)]) { fprintf(stderr, "WL not flip-symmetric\n"); return 2; }
    }
    Front e = {0};
    gen(0, 0, &e, &e);
    qsort(S, NS, sizeof(uint64_t), cmpu);
    fprintf(stderr, "generated %zu states\n", NS);
    alive = malloc(NS); memset(alive, 1, NS);
    uint8_t *nal = malloc(NS);
    member = alive;
    for (int it = 0;; it++) {
        size_t cnt = 0;
        for (size_t i = 0; i < NS; i++) {
            nal[i] = alive[i] && has_succ(S[i]) && has_succ(flipu(S[i]));
            cnt += nal[i];
        }
        int same = !memcmp(alive, nal, NS);
        memcpy(alive, nal, NS);
        fprintf(stderr, "trim %d: %zu live\n", it, cnt);
        if (same) {   /* compact */
            size_t k = 0;
            for (size_t i = 0; i < NS; i++) if (alive[i]) S[k++] = S[i];
            NS = k; memset(alive, 1, NS);
            printf("w=%d core=%zu\n", W, NS); fflush(stdout);
            break;
        }
    }
    P = calloc(NS, sizeof(int32_t));
    int conv = 0, sw;
    for (sw = 0; sw < maxsweep; sw++) {
        nchg = 0;
        for (size_t i = 0; i < NS; i++) { load(S[i]); mode = 1; cur = P[i] + B * weight(S[i]) - A; rec(0, 0); }
        if (!nchg) { conv = 1; break; }
        if (sw % 50 == 0) fprintf(stderr, "sweep %d: %lld changes\n", sw, nchg);
    }
    if (!conv) { printf("w=%d lambda>%d/%d? no convergence in %d sweeps\n", W, A, B, sw); return 1; }
    int32_t mn = P[0], mx = P[0];
    for (size_t i = 0; i < NS; i++) { if (P[i] > mx) mx = P[i]; if (P[i] < mn) mn = P[i]; }
    printf("w=%d lambda<=%d/%d (converged after %d sweeps; P in [%d,%d] /%d)\n", W, A, B, sw, mn, mx, B); fflush(stdout);
    /* tight cycle */
    uint8_t *tl = malloc(NS), *keep = malloc(NS);
    memset(tl, 1, NS);
    member = tl;
    for (int it = 0;; it++) {
        size_t cnt = 0;
        for (size_t i = 0; i < NS; i++) {
            keep[i] = 0;
            if (!tl[i]) continue;
            load(S[i]); mode = 2; found = 0; cur = P[i] + B * weight(S[i]) - A; rec(0, 0);
            if (found) { keep[i] = 1; cnt++; }
        }
        int same = !memcmp(tl, keep, NS);
        memcpy(tl, keep, NS);
        if (same || !cnt) { fprintf(stderr, "tight core %zu after %d rounds\n", cnt, it); break; }
    }
    int cyc = 0;
    for (size_t s = 0; s < NS && !cyc; s++) {
        if (!tl[s]) continue;
        long *path = malloc(sizeof(long) * (1 << 22)); long n = 0, i = (long)s;
        while (n < (1 << 22)) {
            long k; for (k = n - 1; k >= 0 && path[k] != i; k--) ;
            if (k >= 0) {
                long len = n - k, tot = 0;
                for (long t = k; t < n; t++) tot += weight(S[path[t]]);
                printf("w=%d tight cycle: length %ld, excess %ld => lambda>=%d/%d %s\n", W, len, tot, A, B,
                       (tot * B == (long)A * len) ? "(confirmed)" : "(MISMATCH)");
                cyc = 1; break;
            }
            path[n++] = i;
            load(S[i]); mode = 2; found = 0; cur = P[i] + B * weight(S[i]) - A; rec(0, 0);
            i = tgt;
        }
        free(path); break;
    }
    if (!cyc) printf("w=%d no tight cycle: lambda<%d/%d\n", W, A, B);
    if (argc > 5) {
        FILE *o = fopen(argv[5], "wb");
        uint64_t cnt = NS; fwrite(&cnt, 8, 1, o);
        for (size_t i = 0; i < NS; i++) { fwrite(&S[i], 8, 1, o); fwrite(&P[i], 4, 1, o); }
        fclose(o);
    }
    return 0;
}

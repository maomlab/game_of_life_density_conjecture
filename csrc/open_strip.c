/* Exact open strips of width w (ROADMAP 0.1 / 1.2; OS = paper/period2_open_strips, 2026-12-04).

   State u = a row pair (rows i-1, i) on the columns 0..w+1, as w+2 row-pair letters (4 bits each:
   bit r + 2t, row r in {0,1}, generation t; letter j at bits 4j..4j+3).  u -> u' is valid when the
   3-row band (rows i-1, i, i+1) has every interior pair window (columns j-1, j, j+1, j = 1..w) in the
   window set WL; its weight is the excess of row i on the interior columns (+1 stator, -1 dead).
   lambda(w) = the largest mean weight of a cycle.

   Steps: (1) trim to the core (states with a live successor and a live predecessor; predecessors via
   the vertical flip, which needs WL flip-symmetric -- checked); (2) Bellman-Ford with a rational
   guess a/b: P(u') >= P(u) + b wt(u) - a; convergence proves lambda <= a/b; (3) a cycle of tight edges
   proves lambda >= a/b.  P is written out (OUT) for the Myhill-Nerode count (search/open_strip.py).

   usage: open_strip WLFILE W A B [OUT]
     WLFILE: 262144 bytes, WL[l<<12 | m<<6 | r] for column letters (bit (r+1)+3t, gen t, row r in -1..1)
   env MAXSWEEP (default 5000). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t WL[1 << 18];
static int W, NC;              /* width, columns = W + 2 */
static uint64_t N;
static uint8_t *live, *nlive;  /* bitmaps */
static int32_t *P;
static int A, B;
static int COL[16][4], BOT[64], CHI[16];

#define GET(bm, u) ((bm[(u) >> 3] >> ((u) & 7)) & 1)
#define SET(bm, u) (bm[(u) >> 3] |= (uint8_t)(1 << ((u) & 7)))

static int flipl(int p) { return ((p & 1) << 1) | ((p >> 1) & 1) | ((p & 4) << 1) | ((p >> 1) & 4); }
static uint64_t flipu(uint64_t u) {
    uint64_t v = 0;
    for (int j = 0; j < NC; j++) v |= (uint64_t)flipl((u >> (4 * j)) & 15) << (4 * j);
    return v;
}
static int flipd(int d) { /* column letter: swap rows -1 and +1 */
    return (d & 0x12) | ((d & 1) << 2) | ((d >> 2) & 1) | ((d & 8) << 2) | ((d >> 2) & 8);
}

/* successor enumeration: callback on each u' (mode-specific) */
static int mode;          /* 0: any live successor? 1: relax P  2: find tight successor list */
static int found;
static uint64_t tgt_hit;
static int32_t cur_val;
static long long nchanged;
static int top_[16];
static int d_[16];

static int visit(uint64_t v) {
    if (!GET(live, v)) return 0;
    if (mode == 0) { found = 1; return 1; }
    if (mode == 1) {
        if (cur_val > P[v]) { P[v] = cur_val; nchanged++; }
        return 0;
    }
    if (cur_val == P[v]) { found = 1; tgt_hit = v; return 1; }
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

static int weight(uint64_t u) {
    int s = 0;
    for (int j = 1; j <= W; j++) s += CHI[(u >> (4 * j)) & 15];
    return s;
}

static void load(uint64_t u) { for (int j = 0; j < NC; j++) top_[j] = (u >> (4 * j)) & 15; }

static int has_succ(uint64_t u) { load(u); mode = 0; found = 0; rec(0, 0); return found; }

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: open_strip WLFILE W A B [OUT]\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(WL, 1, sizeof WL, f) != sizeof WL) { fprintf(stderr, "bad WL\n"); return 2; }
    fclose(f);
    W = atoi(argv[2]); A = atoi(argv[3]); B = atoi(argv[4]);
    NC = W + 2; N = 1ULL << (4 * NC);
    int maxsweep = getenv("MAXSWEEP") ? atoi(getenv("MAXSWEEP")) : 5000;
    for (int p = 0; p < 16; p++) {
        for (int x = 0; x < 4; x++) {
            int d = (p & 1) | ((p & 2)) | ((x & 1) << 2) | (((p >> 2) & 1) << 3) | (((p >> 3) & 1) << 4) | (((x >> 1) & 1) << 5);
            COL[p][x] = d;
        }
        int a = (p >> 1) & 1, b = (p >> 3) & 1;
        CHI[p] = (a && b) ? 1 : (!a && !b) ? -1 : 0;
    }
    for (int d = 0; d < 64; d++)
        BOT[d] = ((d >> 1) & 1) | (((d >> 2) & 1) << 1) | (((d >> 4) & 1) << 2) | (((d >> 5) & 1) << 3);
    for (int c = 0; c < (1 << 18); c++) {
        int l = c >> 12, m = (c >> 6) & 63, r = c & 63;
        if (WL[c] != WL[(flipd(l) << 12) | (flipd(m) << 6) | flipd(r)]) { fprintf(stderr, "WL not flip-symmetric\n"); return 2; }
    }
    size_t nb = (size_t)((N + 7) >> 3);
    live = malloc(nb); nlive = malloc(nb);
    memset(live, 0xff, nb);
    /* (1) trimming */
    for (int it = 0;; it++) {
        memset(nlive, 0, nb);
        uint64_t cnt = 0;
        for (uint64_t u = 0; u < N; u++) {
            if (!GET(live, u)) continue;
            if (has_succ(u) && has_succ(flipu(u))) { SET(nlive, u); cnt++; }
        }
        int same = !memcmp(live, nlive, nb);
        memcpy(live, nlive, nb);
        fprintf(stderr, "trim %d: %llu live\n", it, (unsigned long long)cnt);
        if (same) { printf("w=%d core=%llu\n", W, (unsigned long long)cnt); break; }
    }
    /* (2) Bellman-Ford */
    P = malloc(sizeof(int32_t) * N);
    for (uint64_t u = 0; u < N; u++) P[u] = 0;
    int conv = 0, sw;
    for (sw = 0; sw < maxsweep; sw++) {
        nchanged = 0;
        for (uint64_t u = 0; u < N; u++) {
            if (!GET(live, u)) continue;
            load(u); mode = 1; cur_val = P[u] + B * weight(u) - A; rec(0, 0);
        }
        if (!nchanged) { conv = 1; break; }
        if (sw % 50 == 0) fprintf(stderr, "sweep %d: %lld changes\n", sw, nchanged);
    }
    if (!conv) { printf("w=%d lambda>%d/%d? Bellman-Ford did not converge in %d sweeps\n", W, A, B, sw); return 1; }
    int32_t mn = 0, mx = 0;
    for (uint64_t u = 0; u < N; u++) if (GET(live, u)) { if (P[u] > mx) mx = P[u]; if (P[u] < mn) mn = P[u]; }
    printf("w=%d lambda<=%d/%d (converged after %d sweeps; P in [%d,%d] /%d)\n", W, A, B, sw, mn, mx, B);
    /* (3) tight cycle: trim to the states with a tight successor inside the set, then walk */
    uint8_t *tl = malloc(nb), *keep = malloc(nb);
    memcpy(tl, live, nb);
    uint8_t *save_live = live;
    for (int it = 0;; it++) {
        memset(keep, 0, nb);
        uint64_t cnt = 0;
        live = tl;                       /* visit() tests membership in the current set */
        for (uint64_t u = 0; u < N; u++) {
            if (!GET(tl, u)) continue;
            load(u); mode = 2; found = 0; cur_val = P[u] + B * weight(u) - A; rec(0, 0);
            if (found) { SET(keep, u); cnt++; }
        }
        int same = !memcmp(tl, keep, nb);
        memcpy(tl, keep, nb);
        if (it % 20 == 0 || same || !cnt) fprintf(stderr, "tight trim %d: %llu\n", it, (unsigned long long)cnt);
        if (same || !cnt) break;
    }
    int cyc = 0;
    for (uint64_t s = 0; s < N && !cyc; s++) {
        if (!GET(tl, s)) continue;
        uint64_t *path = malloc(sizeof(uint64_t) * (1 << 22)); long n = 0;
        uint64_t u = s;
        while (n < (1 << 22)) {
            long k;
            for (k = n - 1; k >= 0 && path[k] != u; k--) ;
            if (k >= 0) {
                long len = n - k, tot = 0;
                for (long i = k; i < n; i++) tot += weight(path[i]);
                printf("w=%d tight cycle: length %ld, excess %ld => lambda>=%d/%d %s\n", W, len, tot,
                       A, B, (tot * B == (long)A * len) ? "(confirmed)" : "(MISMATCH)");
                cyc = 1; break;
            }
            path[n++] = u;
            load(u); mode = 2; found = 0; cur_val = P[u] + B * weight(u) - A; rec(0, 0);
            u = tgt_hit;
        }
        free(path);
        break;
    }
    live = save_live;
    if (!cyc) printf("w=%d no tight cycle: lambda<%d/%d\n", W, A, B);
    if (argc > 5) {
        FILE *o = fopen(argv[5], "wb");
        uint64_t cnt = 0;
        for (uint64_t u = 0; u < N; u++) if (GET(live, u)) cnt++;
        fwrite(&cnt, 8, 1, o);
        for (uint64_t u = 0; u < N; u++) if (GET(live, u)) { fwrite(&u, 8, 1, o); fwrite(&P[u], 4, 1, o); }
        fclose(o);
    }
    return 0;
}

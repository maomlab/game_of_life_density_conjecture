/* How many rows does a certificate need if its potential may be constant on groups of vertices?  (2026-12-29, ROADMAP G.2; guidance note paper/allperiod_02_strip_batches_roadmap, section 7)

   Input: the graph PRE and the exact certificate NAME (.phi .pre .gw .h [.four], csrc/marked_bf.c), and CLASS: int32 per state, the class of a state in a coarser table.  A cell is the set of
   vertices with the same columns and the same classes of both states.  The potential of a cell is the largest h in it; a vertex whose cell is opened keeps its own.  The certificate holds with
   constant eta + DELTA if H(s) + w <= H(t) + DELTA on every row; a row fails only if s lies in a cell (its H is too large), so s is opened, until nothing fails.  Then: what is left to store,
   the rows out of open vertices and the different rows (cell, letter, cell or vertex) out of the others.
   MODE 1: when s fails, its whole cell is opened (a scheme that lists fine vertices cell by cell).
   MODE 2: the best that these tables phi, f, Theta allow: the potentials of cells and open vertices are free (relaxation from the largest h), and only the cells on cycles of positive weight are opened,
   as a whole.   usage: marked_pool PRE NAME CLASS DELTA (integer, units of 1/D) [MODE] */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
static int top_(int d) { int r = 0; for (int rr = -1; rr <= 0; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << ((rr + 1) + 2 * t); return r; }
static int bot_(int d) { int r = 0; for (int rr = 0; rr <= 1; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << (rr + 2 * t); return r; }
static int flipp(int g) { return ((g & 5) << 1) | ((g >> 1) & 5); }
static void *rd(const char *pre, const char *ext, size_t want) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s%s%s", pre, *ext ? "." : "", ext);
    FILE *f = fopen(nm, "rb"); if (!f) { fprintf(stderr, "cannot read %s\n", nm); exit(2); }
    fseek(f, 0, SEEK_END); const size_t n = ftell(f); rewind(f);
    if (want && n != want) { fprintf(stderr, "%s has %zu bytes, not %zu\n", nm, n, want); exit(2); }
    char *p = malloc(n + 8); if (!p || fread(p, 1, n, f) != n) { fprintf(stderr, "short %s\n", nm); exit(2); } fclose(f); return p;
}
static uint64_t *key; static uint8_t *cc, OWN[1 << 18]; static uint32_t *blk, *pre; static int64_t *PHI, *G, *FOUR; static int T[64], B[64];
static inline int64_t four(uint32_t q, int c, int marks) {
    const uint32_t xp = q >> 18 & 7, yp = q >> 21 & 7, xa = q >> 12 & 7, ya = q >> 15 & 7, xb = q >> 6 & 7, yb = q >> 9 & 7, zp = xp ^ (q >> 3 & 7), za = xa ^ (q & 7), zb = xb ^ marks, xc = c & 7, yc = c >> 3;
    return FOUR[xc | xb << 3 | xa << 6 | xp << 9 | ya << 12 | yp << 15 | yb << 18] - FOUR[yc | yb << 3 | ya << 6 | yp << 9 | za << 12 | zp << 15 | zb << 18]
         + FOUR[(1 << 21) + (xc | yc << 3 | xb << 6 | xa << 9 | xp << 12 | ya << 15 | yp << 18 | yb << 21)];
}
static inline int64_t weight(int64_t i, int byte) {                /* as in csrc/marked_bf.c */
    const uint64_t q = key[i]; const int c = byte & 63; const int64_t k = ((q >> 25) & 0x1FFFFFF) * 64, kk = (q & 0x1FFFFFF) * 64;
    if ((blk[i] >> 30 & 1) && (byte & 64)) return PHI[k + c];
    if ((blk[i] >> 31) && (byte & 128)) return PHI[kk + c];
    const int mp = byte >> 6 & 1, mq = byte >> 7, own = OWN[((q >> 50) << 6) | c];
    return (FOUR ? four(blk[i], c, mp | own << 1 | mq << 2) : 0) + G[(int64_t)pre[i] * 8 + (mp | own << 1 | mq << 2)] + PHI[k + (T[c] | mp << 4 | own << 5)] + PHI[kk + (B[c] | mq << 4 | own << 5)];
}
typedef struct { uint64_t a, b; } Pair;
static uint64_t mix(uint64_t x) { x ^= x >> 31; x *= 0x9E3779B97F4A7C15ULL; return x ^ x >> 29; }
static int cmpp(const void *x, const void *y) { const Pair *p = x, *q = y; return p->a < q->a ? -1 : p->a > q->a ? 1 : p->b < q->b ? -1 : p->b > q->b; }
int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: marked_pool PRE NAME CLASS DELTA [MODE]\n"); return 2; }
    const int64_t *meta = rd(argv[1], "meta", 16); const int64_t nv = meta[0], ne = meta[1], delta = atoll(argv[4]); const int mode = argc > 5 ? atoi(argv[5]) : 0;
    key = rd(argv[1], "key", 8 * nv); uint16_t *deg = rd(argv[1], "deg", 2 * nv); cc = rd(argv[1], "c", ne); uint32_t *dst = rd(argv[1], "dst", 4 * ne); blk = rd(argv[1], "blk", 4 * nv);
    const int64_t K = *(int32_t *)rd(argv[1], "tab", 0);
    PHI = rd(argv[2], "phi", 512 * K); pre = rd(argv[2], "pre", 4 * nv); G = rd(argv[2], "gw", 0); const int64_t *h = rd(argv[2], "h", 8 * nv);
    { char nm[4096]; snprintf(nm, sizeof nm, "%s.four", argv[2]); FILE *f = fopen(nm, "rb"); if (f) { fclose(f); FOUR = rd(argv[2], "four", (size_t)8 * ((1 << 21) + (1 << 24))); } }
    const int32_t *cls = rd(argv[3], "", 4 * K);
    for (int d = 0; d < 64; d++) { T[d] = top_(d); B[d] = flipp(bot_(d)); }
    for (int w = 0; w < (1 << 18); w++) {
        const int d[3] = {w >> 12, (w >> 6) & 63, w & 63}; int n = 0; for (int c = 0; c < 3; c++) for (int r = 0; r < 3; r++) n += (d[c] >> (3 + r)) & 1;
        const int y = (d[1] >> 4) & 1; n -= y; OWN[w] = (uint8_t)((n == 3 || (y && n == 2)) ^ ((d[1] >> 1) & 1));
    }
    int64_t *off = malloc(8 * (nv + 1)); off[0] = 0; for (int64_t i = 0; i < nv; i++) off[i + 1] = off[i] + deg[i];
    /* cells: numbered through a hash table */
    uint64_t cap = 1; while (cap < 2 * (uint64_t)nv) cap <<= 1; const uint64_t mask = cap - 1; uint64_t *hk = malloc(8 * cap); uint32_t *hv = malloc(4 * cap), *cell = malloc(4 * nv); memset(hk, 255, 8 * cap); int64_t nc = 0;
    for (int64_t i = 0; i < nv; i++) {
        const uint64_t q = (key[i] >> 50 << 50) | (uint64_t)cls[(key[i] >> 25) & 0x1FFFFFF] << 25 | (uint64_t)cls[key[i] & 0x1FFFFFF]; uint64_t s = mix(q) & mask;
        while (hk[s] != UINT64_MAX && hk[s] != q) s = (s + 1) & mask;
        if (hk[s] == UINT64_MAX) { hk[s] = q; hv[s] = nc++; } cell[i] = hv[s];
    }
    free(hk); free(hv);
    uint8_t *open = calloc(nv, 1), *copen = calloc(nc, 1); int64_t *H = malloc(8 * nc); int round = 0;
    for (;; round++) {
        for (int64_t c = 0; c < nc; c++) H[c] = INT64_MIN;
        for (int64_t i = 0; i < nv; i++) if (!open[i] && h[i] > H[cell[i]]) H[cell[i]] = h[i];
        int64_t bad = 0;
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:bad)
        for (int64_t i = 0; i < nv; i++) {
            if (open[i]) continue; const int64_t a = H[cell[i]]; int b = 0;
            for (int64_t e = off[i]; e < off[i + 1] && !b; e++) { const uint32_t t = dst[e]; b = a + weight(i, cc[e]) > (open[t] ? h[t] : H[cell[t]]) + delta; }
            if (b) { bad++; open[i] |= 2; if (mode) copen[cell[i]] = 1; }
        }
        if (mode) for (int64_t i = 0; i < nv; i++) if (copen[cell[i]]) open[i] |= 2;
        for (int64_t i = 0; i < nv; i++) if (open[i]) open[i] = 1;
        if (!bad || mode == 2) break;
    }
    if (mode == 2) {
        const int64_t nn = nc + nv; int64_t *V = malloc(8 * nn), *V0 = malloc(8 * nn); uint32_t *pred = malloc(4 * nn), *mark = malloc(4 * nn); uint8_t *act = malloc(nn), *nxt = malloc(nn);
        memset(open, 0, nv); memset(copen, 0, nc); for (round = 0;; round++) {
            for (int64_t c = 0; c < nc; c++) V[c] = INT64_MIN;
            for (int64_t i = 0; i < nv; i++) { V[nc + i] = h[i]; if (h[i] > V[cell[i]]) V[cell[i]] = h[i]; }
            memcpy(V0, V, 8 * nn); memset(pred, 255, 4 * nn); memset(act, 1, nn); int64_t ch = 1, opened = 0; int sw = 0;
#define NODE(i) (copen[cell[i]] ? nc + (int64_t)(i) : (int64_t)cell[i])
            while (ch && !opened) {
                ch = 0; memset(nxt, 0, nn); sw++;
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:ch)
                for (int64_t i = 0; i < nv; i++) {
                    const int64_t n = NODE(i); if (!act[n]) continue; const int64_t a = __atomic_load_n(&V[n], __ATOMIC_RELAXED) - delta;
                    for (int64_t e = off[i]; e < off[i + 1]; e++) {
                        const int64_t t = NODE(dst[e]), v = a + weight(i, cc[e]); int64_t cur = __atomic_load_n(&V[t], __ATOMIC_RELAXED);
                        while (v > cur) if (__atomic_compare_exchange_n(&V[t], &cur, v, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) { pred[t] = n; nxt[t] = 1; ch++; break; }
                    }
                }
                uint8_t *x = act; act = nxt; nxt = x;
                if (sw % 10 == 0 || !ch) {                          /* cycles of the predecessors: positive weight */
                    memset(mark, 0, 4 * nn); uint32_t id = 0;
                    for (int64_t n = 0; n < nn; n++) { if (mark[n] || pred[n] == UINT32_MAX) continue; id++; int64_t j = n; while (pred[j] != UINT32_MAX && !mark[j]) { mark[j] = id; j = pred[j]; }
                        if (pred[j] != UINT32_MAX && mark[j] == id) { int64_t k = j; do { if (k < nc && !copen[k]) { copen[k] = 1; opened++; } k = pred[k]; } while (k != j); } }
                }
            }
            if (round % 20 == 0 || !opened) fprintf(stderr, "  round %d: %d sweeps, %lld cells opened\n", round, sw, (long long)opened);
            if (!opened) break;
        }
        for (int64_t i = 0; i < nv; i++) open[i] = copen[cell[i]];
    }
    int64_t vo = 0, ro = 0, np = 0; for (int64_t i = 0; i < nv; i++) { vo += open[i]; if (open[i]) ro += deg[i]; else np += deg[i]; }
    Pair *P = malloc(sizeof(Pair) * (np + 1)); int64_t m = 0;
    for (int64_t i = 0; i < nv; i++) if (!open[i]) for (int64_t e = off[i]; e < off[i + 1]; e++) { const uint32_t t = dst[e]; P[m++] = (Pair){(uint64_t)cell[i] << 8 | cc[e], open[t] ? (uint64_t)1 << 40 | t : cell[t]}; }
    qsort(P, m, sizeof(Pair), cmpp); int64_t rp = 0; for (int64_t j = 0; j < m; j++) rp += !j || cmpp(&P[j - 1], &P[j]);
    int64_t cu = 0; memset(copen, 0, nc); for (int64_t i = 0; i < nv; i++) if (!open[i] && !copen[cell[i]]) { copen[cell[i]] = 1; cu++; }
    printf("%lld vertices, %lld rows; %lld cells; delta %lld, mode %d: %d rounds, open %lld vertices with %lld rows, pooled %lld cells with %lld rows; stored: %.4f of the vertices, %.4f of the rows\n", (long long)nv, (long long)ne,
           (long long)nc, (long long)delta, mode, round, (long long)vo, (long long)ro, (long long)cu, (long long)rp, (double)(vo + cu) / nv, (double)(ro + rp) / ne);
    return 0;
}

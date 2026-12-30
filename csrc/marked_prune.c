/* Rows of a marked step graph that no oscillator reads (2026-12-27, ROADMAP P.2).

   All eight images of an oscillator are read by strips, so if some image of a block (x, y, z on 3 x 3 cells) is on no infinite path of the graph, the block occurs in no oscillator: its rows go.
   Then vertices without a predecessor or a successor go, other blocks lose their last rows, and so on until nothing changes.  A silent step has no block and stays while its ends do.
   The graph is folded by the vertical flip: a row reads its block and the flip of it.

   input: PRE.meta .key .deg .c .dst .blk (csrc/marked_orbits.c); output: the same files of OUT ('-': only count).  usage: marked_prune PRE OUT|- [BLOCKS]
   BLOCKS (2026-12-28, ROADMAP P.8): 2^27 bits, 1 for the blocks that may occur (search/triple_sat.py: those that exist in the plane), by letters << 9 | marks as in OUT.blk; the others go first. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <omp.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static void *rd(const char *pre, const char *ext, size_t want) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s.%s", pre, ext); FILE *f = fopen(nm, "rb"); if (!f) { fprintf(stderr, "cannot read %s\n", nm); exit(2); }
    fseek(f, 0, SEEK_END); const size_t n = ftell(f); rewind(f); if (n != want) { fprintf(stderr, "%s: %zu bytes, not %zu\n", nm, n, want); exit(2); }
    char *p = malloc(n + 8); if (!p || fread(p, 1, n, f) != n) { fprintf(stderr, "short %s\n", nm); exit(2); } fclose(f); return p;
}
static void wr(const char *pre, const char *ext, const void *p, size_t n) { char nm[4096]; snprintf(nm, sizeof nm, "%s.%s", pre, ext); FILE *f = fopen(nm, "wb"); if (!f || fwrite(p, 1, n, f) != n || fclose(f)) { fprintf(stderr, "cannot write %s\n", nm); exit(2); } }
static uint8_t OWN[1 << 18], *READ, *GOOD;
/* image of a block number: letters of three columns (x bits 0-2, y bits 3-5), then marks of three columns; g = transpose | mirror columns << 1 | mirror rows << 2 */
static uint32_t image(uint32_t b, int g) {
    uint8_t cell[3][3], out[3][3];
    for (int i = 0; i < 3; i++) for (int r = 0; r < 3; r++) cell[i][r] = (uint8_t)((b >> (9 + 6 * (2 - i) + r) & 1) | (b >> (9 + 6 * (2 - i) + 3 + r) & 1) << 1 | (b >> (3 * (2 - i) + r) & 1) << 2);
    for (int i = 0; i < 3; i++) for (int r = 0; r < 3; r++) { int j = i, s = r; if (g & 2) j = 2 - j; if (g & 4) s = 2 - s; if (g & 1) { const int t = j; j = s; s = t; } out[j][s] = cell[i][r]; }
    uint32_t c = 0;
    for (int i = 0; i < 3; i++) for (int r = 0; r < 3; r++) c |= (uint32_t)(out[i][r] & 1) << (9 + 6 * (2 - i) + r) | (uint32_t)(out[i][r] >> 1 & 1) << (9 + 6 * (2 - i) + 3 + r) | (uint32_t)(out[i][r] >> 2) << (3 * (2 - i) + r);
    return c;
}
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: marked_prune PRE OUT|- [BLOCKS]\n"); return 2; }
    const double t0 = now(); int64_t *meta = rd(argv[1], "meta", 16); const int64_t nv = meta[0], ne = meta[1];
    uint64_t *key = rd(argv[1], "key", 8 * nv); uint16_t *deg = rd(argv[1], "deg", 2 * nv); uint8_t *cc = rd(argv[1], "c", ne); uint32_t *dst = rd(argv[1], "dst", 4 * ne), *blk = rd(argv[1], "blk", 4 * nv);
    for (int w = 0; w < (1 << 18); w++) {
        const int d[3] = {w >> 12, (w >> 6) & 63, w & 63}; int n = 0; for (int c = 0; c < 3; c++) for (int r = 0; r < 3; r++) n += (d[c] >> (3 + r)) & 1;
        const int y = (d[1] >> 4) & 1; n -= y; OWN[w] = getenv("TWO") && atoi(getenv("TWO")) ? 0 : (uint8_t)((n == 3 || (y && n == 2)) ^ ((d[1] >> 1) & 1));
    }
    int64_t *off = malloc(8 * (nv + 1)); off[0] = 0; for (int64_t i = 0; i < nv; i++) off[i + 1] = off[i] + deg[i]; if (off[nv] != ne) return 2;
    uint8_t *al = malloc(nv), *in = malloc(nv); READ = malloc(1 << 27); GOOD = malloc(1 << 27); memset(al, 1, nv); memset(GOOD, 1, 1 << 27);
    if (argc > 3) {
        FILE *f = fopen(argv[3], "rb"); uint8_t *bits = malloc(1 << 24); if (!f || fread(bits, 1, 1 << 24, f) != 1 << 24) { fprintf(stderr, "cannot read %s\n", argv[3]); return 2; } fclose(f);
        for (uint32_t b = 0; b < 1u << 27; b++) GOOD[b] = bits[b >> 3] >> (b & 7) & 1; free(bits);
    }
#define CODE(i, by) (((blk[i] & 0x3FFFFFFFu) << 3) | (((by) >> 6) & 1) | (OWN[((key[i] >> 50) << 6) | ((by) & 63)] << 1) | (((by) >> 7) << 2))
#define SILENT(i, by) (((blk[i] >> 30 & 1) && ((by) & 64)) || ((blk[i] >> 31) && ((by) & 128)))
#define LIVE(i, e) (al[dst[e]] && (SILENT(i, cc[e]) || GOOD[CODE(i, cc[e])]))
    int64_t na = nv;
    for (int round = 0;; round++) {
        for (;;) {                                                /* vertices on an infinite path */
            memset(in, 0, nv); int64_t n2 = 0;
#pragma omp parallel for schedule(dynamic, 65536)
            for (int64_t i = 0; i < nv; i++) if (al[i]) { int o = 0; for (int64_t e = off[i]; e < off[i + 1]; e++) if (LIVE(i, e)) { o = 1; __atomic_store_n(&in[dst[e]], 1, __ATOMIC_RELAXED); } if (!o) __atomic_store_n(&al[i], 0, __ATOMIC_RELAXED); }
#pragma omp parallel for reduction(+:n2)
            for (int64_t i = 0; i < nv; i++) { if (!in[i]) al[i] = 0; n2 += al[i]; }
            if (n2 == na) break;
            na = n2;
        }
        memset(READ, 0, 1 << 27); int64_t rows = 0, silent = 0, marked = 0;
#pragma omp parallel for schedule(dynamic, 65536) reduction(+:rows, silent, marked)
        for (int64_t i = 0; i < nv; i++) if (al[i]) for (int64_t e = off[i]; e < off[i + 1]; e++) if (LIVE(i, e)) { rows++; if (SILENT(i, cc[e])) silent++; else { const uint32_t b = CODE(i, cc[e]); READ[b] = 1; marked += (b & 511) != 0; } }
        int64_t have = 0, lost = 0, withmark = 0;
#pragma omp parallel for schedule(dynamic, 65536)
        for (uint32_t b = 0; b < 1u << 27; b++) if (__atomic_load_n(&READ[b], __ATOMIC_RELAXED) & 1) __atomic_fetch_or(&READ[image(b, 4)], 2, __ATOMIC_RELAXED);
#pragma omp parallel for schedule(dynamic, 65536) reduction(+:have, lost, withmark)
        for (uint32_t b = 0; b < 1u << 27; b++) if (READ[b]) { int ok = 1; for (int g = 1; g < 8 && ok; g++) ok = READ[image(b, g)] != 0; if (ok) { have++; withmark += (b & 511) != 0; } else { lost++; GOOD[b] = 0; } }
        fprintf(stderr, "round %d: %lld vertices, %lld rows (%lld silent, %lld with a mark in their block); blocks in either orientation: %lld with all images, %lld of them with marks; %lld go (%.0fs)\n", round, (long long)na, (long long)rows, (long long)silent, (long long)marked, (long long)have, (long long)withmark, (long long)lost, now() - t0);
        if (!lost) break;
    }
    if (!strcmp(argv[2], "-")) return 0;
    uint32_t *nw = in ? malloc(4 * nv) : NULL; int64_t nn = 0, me = 0; for (int64_t i = 0; i < nv; i++) { nw[i] = (uint32_t)nn; nn += al[i]; }
    for (int64_t i = 0; i < nv; i++) if (al[i]) {
        const int64_t m0 = me, j = nw[i], a = off[i], b = off[i + 1];
        for (int64_t e = a; e < b; e++) if (LIVE(i, e)) { const uint8_t by = cc[e]; const uint32_t t = nw[dst[e]]; cc[me] = by; dst[me++] = t; }
        /* key, blk, deg are still needed at i when row e is looked at: they move after it, and j <= i */
        key[j] = key[i]; blk[j] = blk[i]; deg[j] = (uint16_t)(me - m0);
    }
    const int64_t mt[2] = {nn, me};
    wr(argv[2], "meta", mt, 16); wr(argv[2], "key", key, 8 * nn); wr(argv[2], "deg", deg, 2 * nn); wr(argv[2], "c", cc, me); wr(argv[2], "dst", dst, 4 * me); wr(argv[2], "blk", blk, 4 * nn);
    printf("vertices %lld edges %lld\n", (long long)nn, (long long)me);
    return 0;
}

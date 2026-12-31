/* The step graph of csrc/marked_orbits.c without the rows that no oscillator reads (csrc/marked_prune.c), in one program (2026-12-30): the same files as the two after each other.
   The two trimmed the same rows twice in 90 passes over all rows, passed them through the disk (25 GB for 4.9e9 rows) and copied them on one core.  Here a vertex that goes takes its rows out of the
   counts of their targets, and a vertex remembers a row that leads on, so between two looks at the blocks only vertices are swept, not rows; the files are written by all threads.
   What is left does not depend on the order: the largest set of rows in which every vertex has a row in and a row out, and every block all its images.
   NODST=1 in the environment: without OUT.dst; the targets follow from the rest (csrc/marked_target.h).
   LEAN_ROWS=n in the environment: with more than n rows before trimming, targets are not kept in memory either but worked out each time, 1e8 a second on four cores (2026-12-30).
   usage: marked_build WL TAB LAST OUT [LOG2CAP] */
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdint.h>
#include <unistd.h>
static int prune_all(const char *out, int64_t nv, uint64_t *key, uint64_t *off, uint32_t *dst, uint8_t *cc);
#define PRUNE_HOOK prune_all
#include "marked_orbits.c"
#include "marked_targets.c"

#define BIT(a, i) (__atomic_load_n(&(a)[(i) >> 6], __ATOMIC_RELAXED) >> ((i) & 63) & 1)
#define SET(a, i) __atomic_fetch_or(&(a)[(i) >> 6], 1ULL << ((i) & 63), __ATOMIC_RELAXED)
#define CLR(a, i) __atomic_fetch_and(&(a)[(i) >> 6], ~(1ULL << ((i) & 63)), __ATOMIC_RELAXED)
#define NBLK (1u << 27)

/* image of a block number: letters of three columns (x bits 0-2, y bits 3-5), then marks of three columns; g = transpose | mirror columns << 1 | mirror rows << 2 */
static uint32_t image(uint32_t b, int g) {
    uint8_t cell[3][3], o[3][3];
    for (int i = 0; i < 3; i++) for (int r = 0; r < 3; r++) cell[i][r] = (uint8_t)((b >> (9 + 6 * (2 - i) + r) & 1) | (b >> (9 + 6 * (2 - i) + 3 + r) & 1) << 1 | (b >> (3 * (2 - i) + r) & 1) << 2);
    for (int i = 0; i < 3; i++) for (int r = 0; r < 3; r++) { int j = i, s = r; if (g & 2) j = 2 - j; if (g & 4) s = 2 - s; if (g & 1) { const int t = j; j = s; s = t; } o[j][s] = cell[i][r]; }
    uint32_t c = 0;
    for (int i = 0; i < 3; i++) for (int r = 0; r < 3; r++) c |= (uint32_t)(o[i][r] & 1) << (9 + 6 * (2 - i) + r) | (uint32_t)(o[i][r] >> 1 & 1) << (9 + 6 * (2 - i) + 3 + r) | (uint32_t)(o[i][r] >> 2) << (3 * (2 - i) + r);
    return c;
}

static int create(const char *pre, const char *ext, int64_t size) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s.%s", pre, ext);
    int fd = open(nm, O_WRONLY | O_CREAT | O_TRUNC, 0660);
    if (fd < 0 || ftruncate(fd, size)) { fprintf(stderr, "cannot write %s\n", nm); exit(2); }
    return fd;
}
static void put(int fd, const void *p, int64_t n, int64_t at) {
    for (int64_t i = 0; i < n;) { ssize_t r = pwrite(fd, (const char *)p + i, n - i, at + i); if (r <= 0) { perror("write"); exit(2); } i += r; }
}

static Tg TG;
static uint32_t lookup(int64_t i, uint8_t by) { const int64_t x = tg_target(TG, TG.key[i], TG.blk[i], by); if (x < 0) { fprintf(stderr, "a row leads to no vertex\n"); exit(2); } return (uint32_t)x; }
#define TO(i, e) (dst ? dst[e] : lookup(i, cc[e]))
/* the run (csrc/marked_target.h) in which the target of a row lies: no search, and what it reads is in the cache for all rows of a vertex.  Where no vertex of the run has gone the target is still there */
static inline uint64_t run_of(uint64_t key, uint32_t blk, uint8_t by) {
    int a = (int)(key >> 56), b = (int)(key >> 50 & 63); uint32_t k = (uint32_t)(key >> 25 & 0x1FFFFFF), q = (uint32_t)(key & 0x1FFFFFF);
    if (blk >> 30 & by >> 6 & 1) k = (uint32_t)TAB[(size_t)k * 64 + (by & 63)];
    else if (blk >> 31 & by >> 7) q = (uint32_t)TAB[(size_t)q * 64 + (by & 63)];
    else {
        const int c = by & 63, o = OWN[a << 12 | b << 6 | c] << 5;
        k = (uint32_t)TAB[(size_t)k * 64 + (TOP[c] | (by >> 6 & 1) << 4 | o)]; q = (uint32_t)TAB[(size_t)q * 64 + (BOT[c] | (by >> 7) << 4 | o)]; a = b; b = c;
    }
    const uint64_t t = canon(a, b, (int32_t)k, (int32_t)q);
    return (t >> 25 & 0x1FFFFFF) * 16 + (uint64_t)tg_slot((int)(t >> 56), (int)(t >> 50 & 63));
}
static inline uint64_t own_run(uint64_t t) { return (t >> 25 & 0x1FFFFFF) * 16 + (uint64_t)tg_slot((int)(t >> 56), (int)(t >> 50 & 63)); }

static int prune_all(const char *out, int64_t nv, uint64_t *key, uint64_t *off, uint32_t *dst, uint8_t *cc) {
    const double t0 = now(); const int64_t words = (nv + 63) / 64;
    uint32_t *blk = malloc(4 * nv + 4); uint16_t *deg = malloc(2 * nv + 2); uint8_t *READ = malloc(NBLK);
    uint64_t *al = malloc(8 * words + 8), *good = malloc(NBLK / 8);
    if (!blk || !deg || !READ || !al || !good) { fprintf(stderr, "out of memory\n"); return 2; }
#pragma omp parallel for schedule(static)
    for (int64_t i = 0; i < nv; i++) { UNPACK(key[i]); blk[i] = block(a_, b_, k_, q_); deg[i] = (uint16_t)(off[i + 1] - off[i]); }
    if (!dst) {
        static uint8_t t8[64], b8[64], f8[64]; uint32_t *run = malloc(128 * (size_t)K); for (int d = 0; d < 64; d++) { t8[d] = (uint8_t)TOP[d]; b8[d] = (uint8_t)BOT[d]; f8[d] = (uint8_t)CF[d]; }
        if (!run || target_runs(nv, key, K, run)) { fprintf(stderr, "vertices out of order\n"); return 2; }
        TG = (Tg){key, blk, NULL, TAB, run, t8, b8, f8, OWN};
        fprintf(stderr, "targets are worked out, not kept\n");
    }
    memset(al, 255, 8 * words); if (nv & 63) al[words - 1] = (1ULL << (nv & 63)) - 1;
    memset(good, 255, NBLK / 8);
#define CODE(i, by) (((blk[i] & 0x3FFFFFFFu) << 3) | (((by) >> 6) & 1) | (OWN[((key[i] >> 50) << 6) | ((by) & 63)] << 1) | (((by) >> 7) << 2))
#define SILENT(i, by) (((blk[i] >> 30 & 1) && ((by) & 64)) || ((blk[i] >> 31) && ((by) & 128)))
    /* a vertex goes when no row leads to it (counted: indeg) or none of its rows leads to a vertex that is there (at[i]: the first that did; rows only ever go, so the search never turns back) */
    uint32_t *indeg = calloc(nv + 1, 4); uint16_t *live = calloc(nv + 1, 2); uint32_t *cur = dst ? NULL : malloc(4 * nv + 4);      /* cur[i]: the target of row live[i] */
    if (!indeg || !live || (!dst && !cur)) { fprintf(stderr, "out of memory\n"); return 2; }
#pragma omp parallel for schedule(dynamic, 16384)
    for (int64_t i = 0; i < nv; i++) for (uint64_t e = off[i]; e < off[i] + deg[i]; e++) { const uint32_t d = TO(i, e); if (cur && e == off[i]) cur[i] = d; __atomic_fetch_add(&indeg[d], 1, __ATOMIC_RELAXED); }
    int64_t na = nv; int sweeps = 0;
    uint64_t *dirty = dst ? NULL : calloc((size_t)K / 4 + 1, 8); if (!dst && !dirty) { fprintf(stderr, "out of memory\n"); return 2; }      /* runs in which a vertex has gone since the last look at all rows */
    for (int round = 0;; round++) {
        for (int64_t gone = 1; gone;) {
            gone = 0; sweeps++;
#pragma omp parallel reduction(+: gone)
            {
                uint32_t *st = malloc(4 << 16); int64_t room = 1 << 16, ns = 0;
#pragma omp for schedule(dynamic, 256)
                for (int64_t w = 0; w < words; w++) for (uint64_t left = __atomic_load_n(&al[w], __ATOMIC_RELAXED); left; left &= left - 1) {
                    const int64_t i = w * 64 + __builtin_ctzll(left); const int n = deg[i]; int j = live[i];
                    if (__atomic_load_n(&indeg[i], __ATOMIC_RELAXED)) {
                        if (dst) { const uint32_t *r = dst + off[i]; while (j < n && !BIT(al, r[j])) j++; }
                        else { uint32_t t = cur[i]; while (j < n && !BIT(al, t)) if (++j < n) t = lookup(i, cc[off[i] + j]); cur[i] = t; }
                        live[i] = (uint16_t)j;
                    } else j = n;
                    if (j < n || !(CLR(al, i) >> (i & 63) & 1)) continue;                    /* the thread that clears the bit takes the rows away */
                    st[ns++] = (uint32_t)i;
                    while (ns) {
                        const uint32_t u = st[--ns]; gone++; if (dirty) SET(dirty, own_run(key[u]));
                        for (uint64_t e = off[u]; e < off[u] + deg[u]; e++) { const uint32_t d = TO(u, e); if (__atomic_sub_fetch(&indeg[d], 1, __ATOMIC_RELAXED) == 0 && CLR(al, d) >> (d & 63) & 1) {
                            if (ns == room) st = realloc(st, 4 * (room *= 2));
                            st[ns++] = d;
                        } }
                    }
                }
                free(st);
            }
            na -= gone;
        }
        memset(READ, 0, NBLK); int64_t rows = 0, silent = 0, have = 0, lost = 0, withmark = 0;
#pragma omp parallel for schedule(dynamic, 256) reduction(+: rows, silent)
        for (int64_t w = 0; w < words; w++) for (uint64_t left = al[w]; left; left &= left - 1) {
            const int64_t i = w * 64 + __builtin_ctzll(left); const uint64_t e0 = off[i]; const int n = deg[i]; int m = 0;
            for (int j = 0; j < n; j++) {                         /* rows to vertices that are gone leave the list */
                const uint8_t by = cc[e0 + j];                  /* cur[i] is right already: the first row that stays is the one the last sweep found */
                if (dst ? !BIT(al, dst[e0 + j]) : BIT(dirty, run_of(key[i], blk[i], by)) && !BIT(al, lookup(i, by))) continue;
                if (m != j) { if (dst) dst[e0 + m] = dst[e0 + j]; cc[e0 + m] = by; }
                m++;
                if (SILENT(i, by)) silent++; else { const uint32_t b = CODE(i, by); if (!__atomic_load_n(&READ[b], __ATOMIC_RELAXED)) __atomic_store_n(&READ[b], 1, __ATOMIC_RELAXED); }
            }
            deg[i] = (uint16_t)m; live[i] = 0; rows += m;
        }
        if (dirty) memset(dirty, 0, 8 * ((size_t)K / 4 + 1));
#pragma omp parallel for schedule(dynamic, 65536)
        for (uint32_t b = 0; b < NBLK; b++) if (__atomic_load_n(&READ[b], __ATOMIC_RELAXED) & 1) __atomic_fetch_or(&READ[image(b, 4)], 2, __ATOMIC_RELAXED);
#pragma omp parallel for schedule(dynamic, 65536) reduction(+: have, lost, withmark)
        for (uint32_t b = 0; b < NBLK; b++) if (READ[b]) { int ok = 1; for (int g = 1; g < 8 && ok; g++) ok = READ[image(b, g)] != 0; if (ok) { have++; withmark += (b & 511) != 0; } else { lost++; CLR(good, b); } }
        fprintf(stderr, "round %d: %lld vertices, %lld rows (%lld silent), %d sweeps so far; blocks in either orientation: %lld with all images, %lld of them with marks; %lld go (%.0fs)\n", round, (long long)na,
                (long long)rows, (long long)silent, sweeps, (long long)have, (long long)withmark, (long long)lost, now() - t0);
        {   /* OUT.gone: the blocks that go, letters << 9 | marks, with their round from bit 27 up: search/marked_lean_close.py gives them weights of their own, and then every allowed step has its inequality */
            char nm[4096]; snprintf(nm, sizeof nm, "%s.gone", out); FILE *f = fopen(nm, round ? "ab" : "wb"); int bad = !f || round > 31;
            for (uint32_t b = 0; !bad && lost && b < NBLK; b++) if (READ[b] && !(good[b >> 6] >> (b & 63) & 1)) { const uint32_t x = b | (uint32_t)round << 27; bad = fwrite(&x, 4, 1, f) != 1; }
            if (bad || fclose(f)) { fprintf(stderr, "cannot write %s\n", nm); exit(2); }
        }
        if (!lost) break;
#pragma omp parallel for schedule(dynamic, 256)
        for (int64_t w = 0; w < words; w++) for (uint64_t left = al[w]; left; left &= left - 1) {
            const int64_t i = w * 64 + __builtin_ctzll(left); const uint64_t e0 = off[i]; const int n = deg[i]; int m = 0;
            for (int j = 0; j < n; j++) {                         /* and those of the blocks that went */
                const uint8_t by = cc[e0 + j];
                if (!SILENT(i, by)) { const uint32_t b = CODE(i, by); if (!(good[b >> 6] >> (b & 63) & 1)) { __atomic_fetch_sub(&indeg[TO(i, e0 + j)], 1, __ATOMIC_RELAXED); continue; } }
                if (cur && !m && j) cur[i] = lookup(i, by);
                if (m != j) { if (dst) dst[e0 + m] = dst[e0 + j]; cc[e0 + m] = by; }
                m++;
            }
            deg[i] = (uint16_t)m;
        }
    }
    free(indeg); free(live); free(cur); free(dirty);
    free(READ); free(good);
    uint32_t *cum = malloc(4 * words + 4); int64_t nn = 0, me = 0;                           /* new numbers: the bits before */
    for (int64_t w = 0; w < words; w++) { cum[w] = (uint32_t)nn; nn += __builtin_popcountll(al[w]); }
#define NEW(d) (cum[(d) >> 6] + (uint32_t)__builtin_popcountll(al[(d) >> 6] & ((1ULL << ((d) & 63)) - 1)))
    const int64_t P = 4096, np = (words + P - 1) / P; int64_t *at = malloc(8 * (np + 1)), *cnt = calloc(np + 1, 8);     /* pieces of 2^18 vertices */
#pragma omp parallel for schedule(dynamic, 16)
    for (int64_t p = 0; p < np; p++) for (int64_t w = p * P; w < words && w < (p + 1) * P; w++) for (uint64_t left = al[w]; left; left &= left - 1) cnt[p] += deg[w * 64 + __builtin_ctzll(left)];
    for (int64_t p = 0; p < np; p++) { at[p] = me; me += cnt[p]; }
    const int64_t mt[2] = {nn, me}; wr(out, "meta", mt, 8, 2);
    const int fk = create(out, "key", 8 * nn), fd = create(out, "deg", 2 * nn), fc = create(out, "c", me), ft = getenv("NODST") && *getenv("NODST") == '1' ? -1 : create(out, "dst", 4 * me), fb = create(out, "blk", 4 * nn);
#pragma omp parallel for schedule(dynamic, 1)
    for (int64_t p = 0; p < np; p++) {
        const int64_t w1 = (p + 1) * P < words ? (p + 1) * P : words, v0 = cum[p * P]; int64_t n = 0, m = 0;
        uint64_t *k = malloc(8 * 64 * P); uint16_t *g = malloc(2 * 64 * P); uint32_t *b = malloc(4 * 64 * P), *t = malloc(4 * cnt[p] + 4); uint8_t *c = malloc(cnt[p] + 1);
        if (!k || !g || !b || !t || !c) { fprintf(stderr, "out of memory\n"); exit(2); }
        for (int64_t w = p * P; w < w1; w++) for (uint64_t left = al[w]; left; left &= left - 1) {
            const int64_t i = w * 64 + __builtin_ctzll(left); k[n] = key[i]; g[n] = deg[i]; b[n++] = blk[i];
            for (uint64_t e = off[i]; e < off[i] + deg[i]; e++) { c[m] = cc[e]; if (ft >= 0) t[m] = NEW(TO(i, e)); m++; }
        }
        put(fk, k, 8 * n, 8 * v0); put(fd, g, 2 * n, 2 * v0); put(fb, b, 4 * n, 4 * v0); put(fc, c, m, at[p]); if (ft >= 0) put(ft, t, 4 * m, 4 * at[p]);
        free(k); free(g); free(b); free(t); free(c);
    }
    if (close(fk) | close(fd) | close(fc) | (ft >= 0 ? close(ft) : 0) | close(fb)) { perror("close"); return 2; }
    fprintf(stderr, "written (%.0fs)\n", now() - t0);
    printf("vertices %lld edges %lld\n", (long long)nn, (long long)me);
    return 0;
}

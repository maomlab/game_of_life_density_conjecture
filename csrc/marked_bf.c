/* Exact integer check of a certificate with a third generation at eta = 0 on the graph of csrc/marked_orbits.c (2026-12-27, ROADMAP P.5).

   Weight of a row (vertex a, b, k, q; byte c | mp << 6 | mq << 7):  w = G[8 pre + marks of b] + PHI[k * 64 + top letter] + PHI[q * 64 + bottom letter, upside down];
   of a silent step of one pair: PHI[state * 64 + letter] alone.  In-place relaxation H[t] = max(H[t], H[s] + w) from the given H until a sweep changes nothing: that happens iff no
   cycle has positive weight.  All sums are int64.  G and PHI are made and checked by search/marked_exact.py; what makes them a proof is checked again by search/marked_check.py.

   With NAME.four (int64, 2^21 + 2^24) also the ties on four columns, numbered as in search/marked_lp.py: FourTies; a row reads two numbers of the first part and one of the second.

   Without PRE.dst (built with NODST=1) the target of a row is worked out from its source, its byte and the table (csrc/marked_target.h, 2026-12-31): 1 byte a row in main memory instead of 5.

   input: PRE.meta .key .deg .c [.dst] .blk .tab; NAME.phi (int64 64 K), NAME.pre (uint32 per vertex), NAME.gw (int64, 8 per prefix), NAME.h0 (int64 per vertex); MAXSWEEPS; writes NAME.h
   usage: marked_bf PRE NAME MAXSWEEPS [RISE]     exit 0 = fixed point, 1 = none (or a potential rose by more than RISE), 2 = error */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <omp.h>
#include "marked_targets.c"
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static int top_(int d) { int r = 0; for (int rr = -1; rr <= 0; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << ((rr + 1) + 2 * t); return r; }
static int bot_(int d) { int r = 0; for (int rr = 0; rr <= 1; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << (rr + 2 * t); return r; }
static int flipp(int g) { return ((g & 5) << 1) | ((g >> 1) & 5); }
static void *rd(const char *pre, const char *ext, size_t want) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s.%s", pre, ext);
    FILE *f = fopen(nm, "rb"); if (!f) { fprintf(stderr, "cannot read %s\n", nm); exit(2); }
    fseek(f, 0, SEEK_END); const size_t n = ftell(f); rewind(f);
    if (want && n != want) { fprintf(stderr, "%s has %zu bytes, not %zu\n", nm, n, want); exit(2); }
    char *p = malloc(n + 8); if (!p || fread(p, 1, n, f) != n) { fprintf(stderr, "short %s\n", nm); exit(2); } fclose(f); return p;
}
static uint64_t *key; static uint8_t *cc, OWN[1 << 18]; static uint32_t *blk, *pre; static int64_t *PHI, *G, *FOUR; static int T[64], B[64];
static inline int64_t four(uint32_t q, int c, int marks) {      /* q: letters of a', a, b, marks of a', a; c: the next letter; marks: those of b */
    const uint32_t xp = q >> 18 & 7, yp = q >> 21 & 7, xa = q >> 12 & 7, ya = q >> 15 & 7, xb = q >> 6 & 7, yb = q >> 9 & 7, zp = xp ^ (q >> 3 & 7), za = xa ^ (q & 7), zb = xb ^ marks, xc = c & 7, yc = c >> 3;
    return FOUR[xc | xb << 3 | xa << 6 | xp << 9 | ya << 12 | yp << 15 | yb << 18] - FOUR[yc | yb << 3 | ya << 6 | yp << 9 | za << 12 | zp << 15 | zb << 18]
         + FOUR[(1 << 21) + (xc | yc << 3 | xb << 6 | xa << 9 | xp << 12 | ya << 15 | yp << 18 | yb << 21)];
}
static inline int64_t weight(int64_t i, int byte) {
    const uint64_t q = key[i]; const int c = byte & 63; const int64_t k = ((q >> 25) & 0x1FFFFFF) * 64, kk = (q & 0x1FFFFFF) * 64;
    if ((blk[i] >> 30 & 1) && (byte & 64)) return PHI[k + c];
    if ((blk[i] >> 31) && (byte & 128)) return PHI[kk + c];
    const int mp = byte >> 6 & 1, mq = byte >> 7, own = OWN[((q >> 50) << 6) | c];
    return (FOUR ? four(blk[i], c, mp | own << 1 | mq << 2) : 0) + G[(int64_t)pre[i] * 8 + (mp | own << 1 | mq << 2)] + PHI[k + (T[c] | mp << 4 | own << 5)] + PHI[kk + (B[c] | mq << 4 | own << 5)];
}
int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: marked_bf PRE NAME MAXSWEEPS [RISE]\n"); return 2; }
    const double t0 = now();
    const int64_t *meta = rd(argv[1], "meta", 16); const int64_t nv = meta[0], ne = meta[1];
    key = rd(argv[1], "key", 8 * nv); uint16_t *deg = rd(argv[1], "deg", 2 * nv); cc = rd(argv[1], "c", ne); blk = rd(argv[1], "blk", 4 * nv);
    const int32_t *tab = rd(argv[1], "tab", 0); const int64_t K = tab[0]; uint32_t *dst = NULL;
    { char nm[4096]; snprintf(nm, sizeof nm, "%s.dst", argv[1]); FILE *f = fopen(nm, "rb"); if (f) { fclose(f); dst = rd(argv[1], "dst", 4 * ne); } }
    PHI = rd(argv[2], "phi", 512 * K); pre = rd(argv[2], "pre", 4 * nv); G = rd(argv[2], "gw", 0); int64_t *H = rd(argv[2], "h0", 8 * nv);
    { char nm[4096]; snprintf(nm, sizeof nm, "%s.four", argv[2]); FILE *f = fopen(nm, "rb"); if (f) { fclose(f); FOUR = rd(argv[2], "four", (size_t)8 * ((1 << 21) + (1 << 24))); } }
    const long maxsw = atol(argv[3]); const int64_t rise = argc > 4 ? atoll(argv[4]) : 0;
    for (int d = 0; d < 64; d++) { T[d] = top_(d); B[d] = flipp(bot_(d)); }
    for (int w = 0; w < (1 << 18); w++) {
        const int d[3] = {w >> 12, (w >> 6) & 63, w & 63}; int n = 0; for (int c = 0; c < 3; c++) for (int r = 0; r < 3; r++) n += (d[c] >> (3 + r)) & 1;
        const int y = (d[1] >> 4) & 1; n -= y; OWN[w] = (uint8_t)((n == 3 || (y && n == 2)) ^ ((d[1] >> 1) & 1));
    }
    Tg tg = {0}; uint8_t t8[64], b8[64], f8[64];
    if (!dst) {
        uint32_t *run = malloc(128 * (size_t)K); if (!run) return 2;
        const int bad = target_runs(nv, key, K, run); if (bad) { fprintf(stderr, "the vertices are not in the order of their keys (%d)\n", bad); return 2; }
        for (int d = 0; d < 64; d++) { t8[d] = (uint8_t)T[d]; b8[d] = (uint8_t)B[d]; f8[d] = (uint8_t)((d & 1) << 2 | (d & 2) | (d >> 2 & 1) | (d & 8) << 2 | (d & 16) | (d >> 2 & 8)); }
        tg = (Tg){key, blk, NULL, tab + 1, run, t8, b8, f8, OWN};
        fprintf(stderr, "targets are worked out (%.0fs)\n", now() - t0);
    }
#define TARGET(i, e) (dst ? (int64_t)dst[e] : tg_target(tg, key[i], blk[i], cc[e]))
    int64_t *H0 = malloc(8 * nv), *off = malloc(8 * (nv + 1)); memcpy(H0, H, 8 * nv);
    off[0] = 0; for (int64_t i = 0; i < nv; i++) off[i + 1] = off[i] + deg[i];
    if (off[nv] != ne) { fprintf(stderr, "degrees do not match\n"); return 2; }
    uint8_t *act = malloc(nv); memset(act, 1, nv);
    for (long sw = 1; sw <= maxsw; sw++) {
        int64_t changed = 0, up = 0, nact = 0, lost = 0;
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:changed, nact, lost) reduction(max:up)
        for (int64_t i = 0; i < nv; i++) {
            if (!__atomic_exchange_n(&act[i], 0, __ATOMIC_ACQ_REL)) continue;
            nact++;
            const int64_t h = __atomic_load_n(&H[i], __ATOMIC_ACQUIRE);
            for (int64_t e = off[i]; e < off[i + 1]; e++) {
                const int64_t t = TARGET(i, e); if (t < 0) { lost++; continue; }
                const int64_t v = h + weight(i, cc[e]); int64_t cur = __atomic_load_n(&H[t], __ATOMIC_RELAXED);
                while (v > cur) if (__atomic_compare_exchange_n(&H[t], &cur, v, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
                    changed++; __atomic_store_n(&act[t], 1, __ATOMIC_RELEASE); if (v - H0[t] > up) up = v - H0[t]; break;
                }
            }
        }
        if (lost) { fprintf(stderr, "%lld rows lead to no vertex\n", (long long)lost); return 2; }
        if (sw <= 3 || sw % 50 == 0) fprintf(stderr, "  sweep %ld: %lld active, %lld relaxations, largest rise %lld (%.0fs)\n", sw, (long long)nact, (long long)changed, (long long)up, now() - t0);
        if (!changed) {                                             /* a last pass over every row, without the active list */
            int64_t bad = 0;
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:bad)
            for (int64_t i = 0; i < nv; i++) for (int64_t e = off[i]; e < off[i + 1]; e++) { const int64_t t = TARGET(i, e); bad += t < 0 || H[i] + weight(i, cc[e]) > H[t]; }
            if (bad) { fprintf(stderr, "  %lld rows fail the last pass; going on\n", (long long)bad); memset(act, 1, nv); continue; }
            printf("CERTIFIED %lld rows, %ld sweeps (%.0fs)\n", (long long)ne, sw, now() - t0);
            char nm[4096]; snprintf(nm, sizeof nm, "%s.h", argv[2]); FILE *f = fopen(nm, "wb"); if (!f || fwrite(H, 8, nv, f) != (size_t)nv || fclose(f)) { fprintf(stderr, "cannot write %s\n", nm); return 2; }
            return 0;
        }
        if (rise && up > rise) { printf("NOT_CERTIFIED: a potential rose by %lld after %ld sweeps (%.0fs)\n", (long long)up, sw, now() - t0); return 1; }
    }
    printf("NOT_CERTIFIED within %ld sweeps (%.0fs)\n", maxsw, now() - t0);
    return 1;
}

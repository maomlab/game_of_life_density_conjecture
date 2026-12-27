/* Exact integer check of a coupled certificate on the symmetry-folded step graph of csrc/implicit_orbits.c (2026-12-24).

   Weight of an edge (a, b, p, q) -c-> t:  w = WX[a<<12|b<<6|c] + PHI[p*16 + TOP c] + PHI[q*16 + flip(BOT c)]: the bottom pair
   is read upside down, and phi is odd under the flip.
   In-place relaxation H[t] = max(H[t], H[s] + w) from the given H (or 0) until a sweep changes nothing: that happens iff
   no cycle has positive weight.  WX and PHI must be invariant under the symmetries (search/strip_implicit_cert.py makes them
   so and checks it); then the statement holds on the whole product graph.  All sums are int64.

   input: PRE.meta .key .deg .c .dst; PHI (int64 K*16, K the states of the automaton in PRE); WX (int64 2^18); H0 (int64 nv) or "-"; MAXSWEEPS; HOUT or "-".
   exit 0 = fixed point, 1 = none within MAXSWEEPS, 2 = error.  If H rises by more than RISE (argument 7, default off)
   anywhere, the run stops early with exit 1: with H0 close to feasible such a rise means a positive cycle in practice. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include <time.h>
#include <omp.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static int top_(int d) { int r = 0; for (int rr = -1; rr <= 0; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << ((rr + 1) + 2 * t); return r; }
static int bot_(int d) { int r = 0; for (int rr = 0; rr <= 1; rr++) for (int t = 0; t <= 1; t++) if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << (rr + 2 * t); return r; }
static int flipp(int g) { return ((g & 5) << 1) | ((g >> 1) & 5); }
static void *rd(const char *pre, const char *ext, size_t *len) {
    char nm[4096]; snprintf(nm, sizeof nm, "%s%s%s", pre, *ext ? "." : "", ext);
    int fd = open(nm, O_RDONLY); struct stat st;
    if (fd < 0 || fstat(fd, &st)) { fprintf(stderr, "cannot read %s\n", nm); exit(2); }
    char *p = malloc(st.st_size + 8); size_t n = 0;
    while (n < (size_t)st.st_size) { ssize_t r = read(fd, p + n, st.st_size - n < (1 << 30) ? st.st_size - n : (1 << 30)); if (r <= 0) { fprintf(stderr, "short %s\n", nm); exit(2); } n += r; }
    close(fd); if (len) *len = st.st_size;
    return p;
}
/* env TIME_TERM=file: the coupling in time on 3 x w blocks (search/strip_time_words.py): int64 n = 8^w, uint64 history per vertex (block code of x in the high half, of F(x) in the low one),
   int64 theta[n + 8] (the last 8: 0).  The edge weight gets theta[8 hx + (c & 7)] - theta[8 hy + (c >> 3)]. */
static uint64_t *HIST; static int64_t *TH;
static inline int64_t timew(int64_t i, int c) { return HIST ? TH[(HIST[i] >> 32) * 8 + (c & 7)] - TH[(HIST[i] & 0xFFFFFFFFu) * 8 + (c >> 3)] : 0; }
int main(int argc, char **argv) {
    if (argc < 7) { fprintf(stderr, "usage: orbit_bf PRE PHI WX H0|- MAXSWEEPS HOUT|- [RISE]\n"); return 2; }
    double t0 = now(); size_t len, plen;
    int64_t *meta = rd(argv[1], "meta", NULL); int64_t nv = meta[0], ne = meta[1];
    uint64_t *key = rd(argv[1], "key", &len); if (len != 8 * (size_t)nv) return 2;
    uint8_t *deg = rd(argv[1], "deg", NULL), *cc = rd(argv[1], "c", &len); if (len != (size_t)ne) return 2;
    uint32_t *dst = rd(argv[1], "dst", NULL);
    int64_t *PHI = rd(argv[2], "", &plen), *WX = rd(argv[3], "", &len); if (len != 8 << 18) { fprintf(stderr, "bad WX\n"); return 2; }
    int64_t *H = strcmp(argv[4], "-") ? rd(argv[4], "", &len) : calloc(nv, 8);
    if (getenv("TIME_TERM")) {
        int64_t *t = rd(getenv("TIME_TERM"), "", &len); if (len != 8 * (size_t)(1 + nv + t[0] + 8)) { fprintf(stderr, "bad TIME_TERM\n"); return 2; }
        HIST = (uint64_t *)t + 1; TH = t + 1 + nv;
        for (int64_t i = 0; i < nv; i++) if ((int64_t)(HIST[i] >> 32) * 8 > t[0] || (int64_t)(HIST[i] & 0xFFFFFFFFu) * 8 > t[0]) { fprintf(stderr, "bad history\n"); return 2; }
    }
    long maxsw = atol(argv[5]); int64_t rise = argc > 7 ? atoll(argv[7]) : 0;
    int64_t *H0 = malloc(8 * nv); memcpy(H0, H, 8 * nv);
    int64_t *off = malloc(8 * (nv + 1)); off[0] = 0; for (int64_t i = 0; i < nv; i++) off[i + 1] = off[i] + deg[i];
    if (off[nv] != ne) { fprintf(stderr, "degrees do not match\n"); return 2; }
    int T[64], B[64]; for (int d = 0; d < 64; d++) { T[d] = top_(d); B[d] = flipp(bot_(d)); }
    uint8_t *act = malloc(nv), *nxt = calloc(nv, 1); memset(act, 1, nv);      /* only sources that rose since */
    for (long sw = 1; sw <= maxsw; sw++) {
        int64_t changed = 0, up = 0, nact = 0;
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:changed, nact) reduction(max:up)
        for (int64_t i = 0; i < nv; i++) {
            if (!__atomic_exchange_n(&act[i], 0, __ATOMIC_ACQ_REL)) continue;
            nact++;
            uint64_t q = key[i]; int64_t w0 = (int64_t)(q >> 50) << 6, k = ((q >> 25) & 0x1FFFFFF) * 16, kk = (q & 0x1FFFFFF) * 16;
            int64_t h = __atomic_load_n(&H[i], __ATOMIC_ACQUIRE);
            for (int64_t e = off[i]; e < off[i + 1]; e++) {
                int c = cc[e]; int64_t v = h + WX[w0 | c] + PHI[kk + B[c]] + PHI[k + T[c]] + timew(i, c);
                int64_t cur = __atomic_load_n(&H[dst[e]], __ATOMIC_RELAXED);
                while (v > cur) if (__atomic_compare_exchange_n(&H[dst[e]], &cur, v, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
                    changed++; __atomic_store_n(&act[dst[e]], 1, __ATOMIC_RELEASE);
                    if (v - H0[dst[e]] > up) up = v - H0[dst[e]];
                    break;
                }
            }
        }
        if (sw <= 3 || sw % 50 == 0) fprintf(stderr, "  sweep %ld: %lld active, %lld relaxations, largest rise %lld (%.0fs)\n", sw, (long long)nact, (long long)changed, (long long)up, now() - t0);
        if (!changed) {
            /* a last pass over every edge, without the active list */
            int64_t bad = 0;
#pragma omp parallel for schedule(dynamic, 16384) reduction(+:bad)
            for (int64_t i = 0; i < nv; i++) {
                uint64_t q = key[i]; int64_t w0 = (int64_t)(q >> 50) << 6, k = ((q >> 25) & 0x1FFFFFF) * 16, kk = (q & 0x1FFFFFF) * 16;
                for (int64_t e = off[i]; e < off[i + 1]; e++) { int c = cc[e]; bad += H[i] + WX[w0 | c] + PHI[kk + B[c]] + PHI[k + T[c]] + timew(i, c) > H[dst[e]]; }
            }
            if (bad) { fprintf(stderr, "  %lld edges fail the last pass; going on\n", (long long)bad); memset(act, 1, nv); continue; }
            printf("CERTIFIED %lld edges, %ld sweeps (%.0fs)\n", (long long)ne, sw, now() - t0);
            if (strcmp(argv[6], "-")) { FILE *f = fopen(argv[6], "wb"); if (!f || fwrite(H, 8, nv, f) != (size_t)nv || fclose(f)) { fprintf(stderr, "cannot write H\n"); return 2; } }
            return 0;
        }
        if (rise && up > rise) { printf("NOT_CERTIFIED: a potential rose by %lld after %ld sweeps (%.0fs)\n", (long long)up, sw, now() - t0); return 1; }
    }
    printf("NOT_CERTIFIED within %ld sweeps (%.0fs)\n", maxsw, now() - t0);
    (void)nxt;
    return 1;
}

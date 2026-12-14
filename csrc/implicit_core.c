/* One core round on an implicit product ([WS] E.3, 2026-12-13).

   The windows of W read by cycle edges of the strip product graph, computed without an edge list and without
   the joint up x down skeleton table.  A row pair's skeleton state is the pair (u, d) of an upward extension
   automaton state u (table TU, depth du) and a downward one d (the upward automaton of depth dd read on
   vertically flipped letters, table TD), exactly as gol_density.strips.product_skeleton(extension_skeleton(W,
   du, 'up'), extension_skeleton(W, dd, 'down')).  A product vertex is (type, a, b, top (u, d), bottom (u, d))
   with the window automaton of csrc/product_build.c (start, '1', '2u', '2c'); its successors are generated
   from the window bitmap and the two tables.  Vertices are discovered and numbered by the DFS itself (an
   open-addressing hash table of 128-bit keys), and the strong components come from Pearce's space-efficient
   variant of Tarjan's algorithm (one index word per vertex; Pearce 2016, PEA_FIND_SCC2, made iterative).
   An edge s -> t lies on a cycle iff s and t are in the same component (self-loops included).

   Memory: 24 bytes per hash slot (key, index) at load <= 0.6, plus the DFS and component stacks (10 + 8 bytes
   per entry, at most the number of vertices).

   input files: WL (262144 bytes, WL[l<<12 | m<<6 | r]); TU and TD in csrc/ext_automaton2.c's output format
   (int32 K, int32 start, int32 table[K*16], -1 = reject).
   output: OUT, 262144 bytes, 1 where the window (l, m, r) is read by a cycle edge; stats on stdout.
   usage: implicit_core WL TU TD OUT */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint8_t WL[1 << 18], ONC[1 << 18];
static int32_t KU, SU, *TU, KD, SD, *TD;
static int TOP[64], BOT[64], FL[16];
static uint8_t leftok[64], pairok[64][64];

static int top_(int d) {
    int r = 0;
    for (int rr = -1; rr <= 0; rr++)
        for (int t = 0; t <= 1; t++)
            if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << ((rr + 1) + 2 * t);
    return r;
}
static int bot_(int d) {
    int r = 0;
    for (int rr = 0; rr <= 1; rr++)
        for (int t = 0; t <= 1; t++)
            if ((d >> ((rr + 1) + 3 * t)) & 1) r |= 1 << (rr + 2 * t);
    return r;
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

/* key: lo = type(2) a(6) b(6) u(25) d(25); hi = uu(25) dd(25); empty slot: hi = ~0 */
#define M25 0x1FFFFFFULL
static uint64_t *KLO, *KHI, *RIX, CAP, MASK, NV;
static inline uint64_t hsh(uint64_t lo, uint64_t hi) {
    uint64_t h = lo * 0x9E3779B97F4A7C15ULL ^ (hi + 0x632BE59BD9B4E019ULL) * 0xC2B2AE3D27D4EB4FULL;
    return h ^ (h >> 29);
}
static uint64_t slot_of(uint64_t lo, uint64_t hi, int *isnew) {
    uint64_t h = hsh(lo, hi) & MASK;
    while (KHI[h] != UINT64_MAX) {
        if (KLO[h] == lo && KHI[h] == hi) { *isnew = 0; return h; }
        h = (h + 1) & MASK;
    }
    if (10 * (NV + 1) > 6 * CAP) { fprintf(stderr, "hash table full (%llu slots)\n", (unsigned long long)CAP); exit(3); }
    KLO[h] = lo; KHI[h] = hi; NV++; *isnew = 1;
    return h;
}
static inline uint64_t mklo(int type, int a, int b, uint64_t u, uint64_t d) {
    return ((uint64_t)type << 62) | ((uint64_t)a << 56) | ((uint64_t)b << 50) | (u << 25) | d;
}

/* next successor of slot s from letter *cur on; returns 1 and the key (and the letter) or 0 when done */
static int succ(uint64_t s, int *cur, uint64_t *tlo, uint64_t *thi, int *let) {
    uint64_t lo = KLO[s], hi = KHI[s];
    int type = (int)(lo >> 62), a = (int)((lo >> 56) & 63), b = (int)((lo >> 50) & 63);
    int64_t u = (int64_t)((lo >> 25) & M25), d = (int64_t)(lo & M25), uu = (int64_t)((hi >> 25) & M25), dd = (int64_t)(hi & M25);
    for (int c = *cur; c < 64; c++) {
        int ntype;
        if (type == 0) { if (!leftok[c]) continue; ntype = 1; }
        else if (type == 1) { if (!pairok[a][c]) continue; ntype = 2; }
        else { if (!WL[(a << 12) | (b << 6) | c]) continue; ntype = 3; }
        int gt = TOP[c], gb = BOT[c];
        int32_t u2 = TU[u * 16 + gt], d2 = TD[d * 16 + FL[gt]], uu2 = TU[uu * 16 + gb], dd2 = TD[dd * 16 + FL[gb]];
        if (u2 < 0 || d2 < 0 || uu2 < 0 || dd2 < 0) continue;
        int na = ntype == 1 ? c : ntype == 2 ? a : b, nb = ntype == 1 ? 0 : c;
        *tlo = mklo(ntype, na, nb, (uint64_t)u2, (uint64_t)d2);
        *thi = ((uint64_t)uu2 << 25) | (uint64_t)dd2;
        *let = c;
        *cur = c + 1;
        return 1;
    }
    *cur = 64;
    return 0;
}

static int32_t *readtab(const char *fn, int32_t *K, int32_t *S) {
    FILE *f = fopen(fn, "rb");
    if (!f || fread(K, 4, 1, f) != 1 || fread(S, 4, 1, f) != 1) { fprintf(stderr, "bad table %s\n", fn); exit(2); }
    if (*K > (int32_t)M25) { fprintf(stderr, "automaton too large for the 25-bit key\n"); exit(2); }
    int32_t *T = malloc(4 * (size_t)*K * 16);
    if (fread(T, 4, (size_t)*K * 16, f) != (size_t)*K * 16) { fprintf(stderr, "short table %s\n", fn); exit(2); }
    fclose(f);
    return T;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: implicit_core WL TU TD OUT\n"); return 2; }
    double t0 = now();
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(WL, 1, sizeof WL, f) != sizeof WL) { fprintf(stderr, "bad WL\n"); return 2; }
    fclose(f);
    TU = readtab(argv[2], &KU, &SU);
    TD = readtab(argv[3], &KD, &SD);
    for (int d = 0; d < 64; d++) { TOP[d] = top_(d); BOT[d] = bot_(d); }
    for (int g = 0; g < 16; g++) FL[g] = ((g & 1) << 1) | ((g >> 1) & 1) | ((g & 4) << 1) | ((g >> 1) & 4);
    for (int c = 0; c < (1 << 18); c++) if (WL[c]) { leftok[c >> 12] = 1; pairok[c >> 12][(c >> 6) & 63] = 1; }

    CAP = getenv("IMPLICIT_CAP") ? strtoull(getenv("IMPLICIT_CAP"), NULL, 10) : (1ULL << 24);
    { uint64_t c = 1; while (c < CAP) c <<= 1; CAP = c; }
    MASK = CAP - 1;
    KLO = malloc(8 * CAP); KHI = malloc(8 * CAP); RIX = calloc(CAP, 8);
    if (!KLO || !KHI || !RIX) { fprintf(stderr, "out of memory for %llu slots\n", (unsigned long long)CAP); return 3; }
    memset(KHI, 0xff, 8 * CAP);
    fprintf(stderr, "up automaton %d states (depth file %s), down %d; table %llu slots (%.1f GB)\n", KU, argv[2], KD,
            (unsigned long long)CAP, 24.0 * CAP / 1e9);

    /* Pearce, iterative */
    uint64_t fcap = 1 << 20, fn = 0, scap = 1 << 20, sn = 0;
    uint64_t *fv = malloc(8 * fcap), *S = malloc(8 * scap);
    uint8_t *fcur = malloc(fcap), *froot = malloc(fcap);
    uint64_t index = 1, cnum = UINT64_MAX - 1, maxdepth = 0;
    int isnew;
    uint64_t s0 = slot_of(mklo(0, 0, 0, (uint64_t)SU, (uint64_t)SD), ((uint64_t)SU << 25) | (uint64_t)SD, &isnew);
    RIX[s0] = index++; fv[0] = s0; fcur[0] = 0; froot[0] = 1; fn = 1;
    uint64_t steps = 0;
    while (fn) {
        uint64_t v = fv[fn - 1];
        int cur = fcur[fn - 1], let;
        uint64_t tlo, thi;
        if (succ(v, &cur, &tlo, &thi, &let)) {
            fcur[fn - 1] = (uint8_t)cur;
            uint64_t t = slot_of(tlo, thi, &isnew);
            if (isnew) {
                if (fn == fcap) { fcap *= 2; fv = realloc(fv, 8 * fcap); fcur = realloc(fcur, fcap); froot = realloc(froot, fcap); }
                RIX[t] = index++; fv[fn] = t; fcur[fn] = 0; froot[fn] = 1; fn++;
                if (fn > maxdepth) maxdepth = fn;
            } else if (RIX[t] < RIX[v]) { RIX[v] = RIX[t]; froot[fn - 1] = 0; }
            if ((++steps & ((1ULL << 27) - 1)) == 0)
                fprintf(stderr, "  %llu vertices, %llu edges, DFS depth %llu (%.0fs)\n", (unsigned long long)NV,
                        (unsigned long long)steps, (unsigned long long)fn, now() - t0);
            continue;
        }
        fcur[fn - 1] = 64;
        if (froot[fn - 1]) {
            index--;
            while (sn && RIX[v] <= RIX[S[sn - 1]]) { RIX[S[--sn]] = cnum; index--; }
            RIX[v] = cnum--;
        } else {
            if (sn == scap) { scap *= 2; S = realloc(S, 8 * scap); }
            S[sn++] = v;
        }
        fn--;
        if (fn && RIX[v] < RIX[fv[fn - 1]]) { RIX[fv[fn - 1]] = RIX[v]; froot[fn - 1] = 0; }
    }
    free(fv); free(fcur); free(froot); free(S);
    uint64_t ncomp = UINT64_MAX - 1 - cnum;
    fprintf(stderr, "SCC: %llu vertices, %llu edges, %llu components, max DFS depth %llu (%.0fs)\n",
            (unsigned long long)NV, (unsigned long long)steps, (unsigned long long)ncomp, (unsigned long long)maxdepth, now() - t0);

    /* the windows read by cycle edges */
    uint64_t ncyc = 0, nvc = 0;
    for (uint64_t s = 0; s < CAP; s++) {
        if (KHI[s] == UINT64_MAX) continue;
        int type = (int)(KLO[s] >> 62);
        if (type < 2) continue;
        int cur = 0, let, on = 0;
        uint64_t tlo, thi;
        int a = (int)((KLO[s] >> 56) & 63), b = (int)((KLO[s] >> 50) & 63);
        while (succ(s, &cur, &tlo, &thi, &let)) {
            int nw;
            uint64_t t = slot_of(tlo, thi, &nw);
            if (nw) { fprintf(stderr, "a successor was not discovered\n"); return 4; }
            if (RIX[t] == RIX[s]) { ONC[(a << 12) | (b << 6) | let] = 1; ncyc++; on = 1; }
        }
        nvc += on;
    }
    int nw = 0;
    for (int c = 0; c < (1 << 18); c++) nw += ONC[c];
    f = fopen(argv[4], "wb");
    fwrite(ONC, 1, sizeof ONC, f);
    fclose(f);
    fprintf(stderr, "cycle edges %llu, vertices with a cycle out-edge %llu, windows on cycles %d (%.0fs)\n",
            (unsigned long long)ncyc, (unsigned long long)nvc, nw, now() - t0);
    printf("{\"nverts\": %llu, \"edges\": %llu, \"components\": %llu, \"cycle_edges\": %llu, \"windows_on_cycles\": %d, \"up_states\": %d, \"down_states\": %d}\n",
           (unsigned long long)NV, (unsigned long long)steps, (unsigned long long)ncomp, (unsigned long long)ncyc, nw, KU, KD);
    return 0;
}

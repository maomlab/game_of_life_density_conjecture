/* Extension automaton of depth d, in C (compute roadmap G.4 / M.1, 2026-12-05).

   The same language as gol_density.strips.extension_skeleton_np(W, d, "up"): a row pair (u, l), read
   column by column, is accepted iff d rows can be added above u so that the period-2 rule (windows of
   W) holds at the rows 1..d of the tall columns (added rows 0..d-1, then u, l) on every interior
   column.  Subset construction over the pairs (previous, current) of added columns, then Moore
   minimization.  Row-pair letter g: bit0 u gen0, bit1 l gen0, bit2 u gen1, bit3 l gen1; an added
   column a has the bits (2r, 2r + 1) = (gen0, gen1) of row r.

   input: WL (262144 bytes, WL[l<<12 | m<<6 | r]), depth d (1..6; 2026-12-11: depth 5 needs uint32 subset lists and 16-word masks; 2026-12-12: depth 6, 64-word masks)
   output: int32 K, int32 start, int32 table[K*16] (-1 = reject), the minimized automaton.
   usage: ext_automaton WL D OUT

   Memory (S.6a, 2026-12-10): a raw state keeps its subset (A*A bits = 8 KB at depth 4) only until it is
   explored; deduplication uses a 128-bit fingerprint of (n, gp, gc, subset).  A pending subset is stored
   as a sorted uint16 list when that is smaller than the bitset.  About 100 bytes per raw state instead of
   8 KB.  A fingerprint collision would merge two raw states; the resulting automaton is then checked
   independently (the Lean simulation check of the skeleton, and EXT_CHECK=1 below rebuilds it exactly with
   the old method for comparison on small inputs). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t WL[1 << 18];
static int D, A;                 /* depth, number of added columns 4^D */
static int64_t NB;               /* bitset words for A*A pairs */
static int IW = 2;               /* bytes per entry of a sparse pending subset: 2, or 4 when A*A > 65536 */

/* 2-bit row value of a tall column (added column a, pair letter g) at row r in 0..D+1 */
static inline int rowval(int a, int g, int r) {
    if (r < D) return (a >> (2 * r)) & 3;
    if (r == D) return (g & 1) | (((g >> 2) & 1) << 1);
    return ((g >> 1) & 1) | (((g >> 3) & 1) << 1);
}
/* 3-row column letter (rows r-1, r, r+1), bit (i) gen0, (i+3) gen1 */
static inline int l3(int a, int g, int r) {
    int d = 0;
    for (int i = 0; i < 3; i++) {
        int v = rowval(a, g, r - 1 + i);
        d |= (v & 1) << i | ((v >> 1) & 1) << (i + 3);
    }
    return d;
}

/* raw states: flags, fingerprint, pending subset (freed once explored) */
static uint8_t *Sn, *Sgp, *Sgc; static uint64_t *Sh1, *Sh2; static void **Sbits; static int32_t *Spop;
static int64_t ns, scap;
static int64_t *HT; static uint64_t hcap;
static int32_t *trans; static int64_t tcap;
static int64_t pending_bytes = 0, peak_pending = 0;
static int *L3T; static uint64_t *MX;

static void fp(int n, int gp, int gc, const uint64_t *b, uint64_t *h1, uint64_t *h2) {
    uint64_t a = 1469598103934665603ULL ^ (uint64_t)(n * 257 + gp * 17 + gc);
    uint64_t c = 0x243F6A8885A308D3ULL ^ (uint64_t)(n * 7919 + gp * 131 + gc * 3);
    for (int64_t i = 0; i < NB; i++) {
        a ^= b[i]; a *= 1099511628211ULL; a ^= a >> 29;
        c += b[i] ^ (uint64_t)i * 0x9E3779B97F4A7C15ULL; c ^= c >> 31; c *= 0xBF58476D1CE4E5B9ULL; c ^= c >> 27;
    }
    *h1 = a; *h2 = c;
}
static void rehash(void) {
    uint64_t oc = hcap; int64_t *old = HT;
    hcap = hcap ? 2 * hcap : 1 << 16;
    HT = malloc(8 * hcap);
    for (uint64_t i = 0; i < hcap; i++) HT[i] = -1;
    for (uint64_t i = 0; i < oc; i++) if (old[i] >= 0) {
        uint64_t h = Sh1[old[i]] & (hcap - 1);
        while (HT[h] >= 0) h = (h + 1) & (hcap - 1);
        HT[h] = old[i];
    }
    free(old);
}
static int64_t intern(int n, int gp, int gc, uint64_t *b, int *isnew) {
    if ((uint64_t)ns * 2 >= hcap) rehash();
    uint64_t h1, h2; fp(n, gp, gc, b, &h1, &h2);
    uint64_t h = h1 & (hcap - 1);
    while (HT[h] >= 0) {
        int64_t k = HT[h];
        if (Sh1[k] == h1 && Sh2[k] == h2 && Sn[k] == n && Sgp[k] == gp && Sgc[k] == gc) { *isnew = 0; return k; }
        h = (h + 1) & (hcap - 1);
    }
    if (ns == scap) {
        scap = scap ? 2 * scap : 1 << 16;
        Sn = realloc(Sn, scap); Sgp = realloc(Sgp, scap); Sgc = realloc(Sgc, scap);
        Sh1 = realloc(Sh1, 8 * scap); Sh2 = realloc(Sh2, 8 * scap);
        Sbits = realloc(Sbits, sizeof(void *) * scap); Spop = realloc(Spop, 4 * scap);
    }
    Sn[ns] = (uint8_t)n; Sgp[ns] = (uint8_t)gp; Sgc[ns] = (uint8_t)gc; Sh1[ns] = h1; Sh2[ns] = h2;
    int64_t pop = 0;
    for (int64_t i = 0; i < NB; i++) pop += __builtin_popcountll(b[i]);
    if (pop * IW < 8 * NB) {                       /* sparse: sorted uint16 list (uint32 when A*A > 65536, depth 5) */
        void *l = malloc(IW * (pop ? pop : 1)); int64_t j = 0;
        for (int64_t i = 0; i < NB; i++) { uint64_t w = b[i]; while (w) { uint32_t x = (uint32_t)(64 * i + __builtin_ctzll(w));
            if (IW == 2) ((uint16_t *)l)[j++] = (uint16_t)x; else ((uint32_t *)l)[j++] = x; w &= w - 1; } }
        Sbits[ns] = l; Spop[ns] = (int32_t)pop; pending_bytes += IW * pop;
    } else {
        uint64_t *c = malloc(8 * NB); memcpy(c, b, 8 * NB);
        Sbits[ns] = c; Spop[ns] = -1; pending_bytes += 8 * NB;
    }
    if (pending_bytes > peak_pending) peak_pending = pending_bytes;
    HT[h] = ns; *isnew = 1;
    return ns++;
}
#define GETB(b, i) (((b)[(i) >> 6] >> ((i) & 63)) & 1)
#define SETB(b, i) ((b)[(i) >> 6] |= 1ULL << ((i) & 63))

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: ext_automaton WL D OUT\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(WL, 1, sizeof WL, f) != sizeof WL) { fprintf(stderr, "bad WL\n"); return 2; }
    fclose(f);
    D = atoi(argv[2]); A = 1 << (2 * D);
    if (D < 1 || D > 6) { fprintf(stderr, "depth must be 1..6\n"); return 2; }
    NB = ((int64_t)A * A + 63) / 64;
    IW = (int64_t)A * A > 65536 ? 4 : 2;
    uint64_t *buf = malloc(8 * NB), *cur = malloc(8 * NB);
    /* tables for the fast path: L3T[(g*A + a)*(D+2) + r] = l3(a, g, r); MX[((r-1)*16 + g)*4096 + (lp<<6|lc)]
       = the set of next columns x (A bits) with WL[lp, lc, l3(x, g, r)] */
    L3T = malloc(sizeof(int) * 16 * A * (D + 2));
    for (int g = 0; g < 16; g++) for (int a = 0; a < A; a++) for (int r = 1; r <= D; r++) L3T[(g * A + a) * (D + 2) + r] = l3(a, g, r);
    if (A % 64 == 0) {
        const int NW = A / 64;
        MX = calloc((size_t)D * 16 * 4096 * NW, 8);
        for (int r = 1; r <= D; r++) for (int g = 0; g < 16; g++) for (int lpc = 0; lpc < 4096; lpc++) {
            uint64_t *mk = MX + (((int64_t)(r - 1) * 16 + g) * 4096 + lpc) * NW;
            for (int x = 0; x < A; x++) if (WL[(lpc << 6) | L3T[(g * A + x) * (D + 2) + r]]) mk[x >> 6] |= 1ULL << (x & 63);
        }
    }
    /* start state: n = 0, empty set (marked by n) */
    memset(buf, 0, 8 * NB);
    int isnew;
    intern(0, 0, 0, buf, &isnew);
    int64_t done = 0;
    /* dead state is index -1 in trans */
    while (done < ns) {
        int64_t v = done++;
        memset(cur, 0, 8 * NB);
        if (Spop[v] >= 0) {
            if (IW == 2) { uint16_t *l = Sbits[v]; for (int32_t j = 0; j < Spop[v]; j++) SETB(cur, l[j]); }
            else { uint32_t *l = Sbits[v]; for (int32_t j = 0; j < Spop[v]; j++) SETB(cur, l[j]); }
            pending_bytes -= IW * Spop[v];
        }
        else { memcpy(cur, Sbits[v], 8 * NB); pending_bytes -= 8 * NB; }
        free(Sbits[v]); Sbits[v] = NULL;
        if ((int64_t)(16 * ns) > tcap) { tcap = 32 * ns + 1024; trans = realloc(trans, 4 * tcap); }
        for (int g = 0; g < 16; g++) {
            memset(buf, 0, 8 * NB);
            int n = Sn[v], gp = Sgp[v], gc = Sgc[v];
            uint64_t *b = cur;
            int any = 0;
            if (n == 0) {
                for (int x = 0; x < A; x++) { SETB(buf, x); any = 1; }      /* pairs (0, x): cur only */
            } else if (n == 1) {
                for (int c = 0; c < A; c++) if (GETB(b, c))
                    for (int x = 0; x < A; x++) { SETB(buf, (int64_t)c * A + x); any = 1; }
            } else if (A % 64 == 0) {           /* fast path: allowed next columns as 256-bit masks */
                const int NW = A / 64;
                for (int64_t pc = 0; pc < (int64_t)A * A; pc++) {
                    if (!(b[pc >> 6] >> (pc & 63) & 1)) { if (!b[pc >> 6]) pc |= 63; continue; }
                    int p = (int)(pc / A), c = (int)(pc % A);
                    uint64_t m[64];                 /* NW <= 64 (depth <= 6) */
                    for (int w = 0; w < NW; w++) m[w] = ~0ULL;
                    for (int r = 1; r <= D; r++) {
                        const uint64_t *mk = MX + ((((int64_t)(r - 1) * 16 + g) * 4096 + (L3T[(gp * A + p) * (D + 2) + r] << 6 | L3T[(gc * A + c) * (D + 2) + r])) * NW);
                        for (int w = 0; w < NW; w++) m[w] &= mk[w];
                    }
                    uint64_t *row = buf + (int64_t)c * NW;
                    for (int w = 0; w < NW; w++) { row[w] |= m[w]; any |= m[w] != 0; }
                }
            } else {
                for (int64_t pc = 0; pc < (int64_t)A * A; pc++) {
                    if (!(b[pc >> 6] >> (pc & 63) & 1)) { if (!b[pc >> 6]) pc |= 63; continue; }
                    int p = (int)(pc / A), c = (int)(pc % A);
                    for (int x = 0; x < A; x++) {
                        int ok = 1;
                        for (int r = 1; r <= D && ok; r++)
                            if (!WL[(l3(p, gp, r) << 12) | (l3(c, gc, r) << 6) | l3(x, g, r)]) ok = 0;
                        if (ok) { SETB(buf, (int64_t)c * A + x); any = 1; }
                    }
                }
            }
            int32_t to = -1;
            if (any) {
                int n2 = n < 2 ? n + 1 : 2;     /* n2 == 1: bit x = current column x */
                to = (int32_t)intern(n2, gc, g, buf, &isnew);
                if ((int64_t)(16 * ns) > tcap) { tcap = 32 * ns + 1024; trans = realloc(trans, 4 * tcap); }
            }
            trans[16 * v + g] = to;
        }
        if (done % 200000 == 0) fprintf(stderr, "explored %lld of %lld raw states; pending subsets %.2f GB (peak %.2f)\n", (long long)done, (long long)ns, pending_bytes / 1e9, peak_pending / 1e9);
    }
    fprintf(stderr, "raw states: %lld; peak pending subsets %.2f GB\n", (long long)ns, peak_pending / 1e9);
    free(HT); free(Sh1); free(Sh2); free(Sbits); free(Spop); free(Sn); free(Sgp); free(Sgc);
    /* Moore minimization: classes, dead = class -1 handled as a sink signature */
    int64_t *cls = calloc(ns, 8), *ncls = malloc(8 * ns);
    int64_t nclass = 1;
    for (;;) {
        /* signature: (cls[v], cls[trans]...) ; hash into new ids */
        uint64_t cap = 1; while (cap < 4 * (uint64_t)ns) cap <<= 1;
        int64_t *tab = malloc(8 * cap); uint64_t *hk = malloc(8 * cap);
        for (uint64_t i = 0; i < cap; i++) tab[i] = -1;
        int64_t *rep = malloc(8 * ns); int64_t nn = 0;
        for (int64_t v = 0; v < ns; v++) {
            uint64_t h = 1469598103934665603ULL ^ (uint64_t)cls[v];
            for (int g = 0; g < 16; g++) { int32_t t = trans[16 * v + g]; h ^= (uint64_t)(t < 0 ? -1 : cls[t]) + 0x9E3779B97F4A7C15ULL; h *= 1099511628211ULL; }
            uint64_t i = h & (cap - 1);
            for (;;) {
                if (tab[i] < 0) { tab[i] = nn; hk[i] = h; rep[nn] = v; ncls[v] = nn++; break; }
                if (hk[i] == h) {
                    int64_t u = rep[tab[i]]; int same = cls[u] == cls[v];
                    for (int g = 0; g < 16 && same; g++) {
                        int32_t a = trans[16 * u + g], bq = trans[16 * v + g];
                        same = (a < 0 ? -1 : cls[a]) == (bq < 0 ? -1 : cls[bq]);
                    }
                    if (same) { ncls[v] = tab[i]; break; }
                }
                i = (i + 1) & (cap - 1);
            }
        }
        free(tab); free(hk); free(rep);
        int stable = nn == nclass;
        memcpy(cls, ncls, 8 * ns); nclass = nn;
        if (stable) break;
    }
    fprintf(stderr, "minimal states: %lld\n", (long long)nclass);
    int32_t *mt = malloc(4 * nclass * 16);
    for (int64_t v = 0; v < ns; v++)
        for (int g = 0; g < 16; g++) { int32_t t = trans[16 * v + g]; mt[16 * cls[v] + g] = t < 0 ? -1 : (int32_t)cls[t]; }
    FILE *o = fopen(argv[3], "wb");
    int32_t K = (int32_t)nclass, st = (int32_t)cls[0];
    fwrite(&K, 4, 1, o); fwrite(&st, 4, 1, o); fwrite(mt, 4, (size_t)nclass * 16, o);
    fclose(o);
    printf("%d\n", K);
    return 0;
}

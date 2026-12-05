/* Extension automaton of depth d, in C (compute roadmap G.4 / M.1, 2026-12-05).

   The same language as gol_density.strips.extension_skeleton_np(W, d, "up"): a row pair (u, l), read
   column by column, is accepted iff d rows can be added above u so that the period-2 rule (windows of
   W) holds at the rows 1..d of the tall columns (added rows 0..d-1, then u, l) on every interior
   column.  Subset construction over the pairs (previous, current) of added columns, then Moore
   minimization.  Row-pair letter g: bit0 u gen0, bit1 l gen0, bit2 u gen1, bit3 l gen1; an added
   column a has the bits (2r, 2r + 1) = (gen0, gen1) of row r.

   input: WL (262144 bytes, WL[l<<12 | m<<6 | r]), depth d (1..4)
   output: int32 K, int32 start, int32 table[K*16] (-1 = reject), the minimized automaton.
   usage: ext_automaton WL D OUT */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t WL[1 << 18];
static int D, A;                 /* depth, number of added columns 4^D */
static int64_t NB;               /* bitset words for A*A pairs */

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

/* raw states */
typedef struct { uint8_t n, gp, gc; uint64_t *bits; uint64_t hash; } St;
static St *S; static int64_t ns, scap;
static int64_t *HT; static uint64_t hcap;
static int32_t *trans; static int64_t tcap;

static uint64_t hsh(int n, int gp, int gc, const uint64_t *b) {
    uint64_t h = 1469598103934665603ULL ^ (uint64_t)(n * 257 + gp * 17 + gc);
    for (int64_t i = 0; i < NB; i++) { h ^= b[i]; h *= 1099511628211ULL; h ^= h >> 29; }
    return h;
}
static void rehash(void) {
    uint64_t oc = hcap; int64_t *old = HT;
    hcap = hcap ? 2 * hcap : 1 << 16;
    HT = malloc(8 * hcap);
    for (uint64_t i = 0; i < hcap; i++) HT[i] = -1;
    for (uint64_t i = 0; i < oc; i++) if (old[i] >= 0) {
        uint64_t h = S[old[i]].hash & (hcap - 1);
        while (HT[h] >= 0) h = (h + 1) & (hcap - 1);
        HT[h] = old[i];
    }
    free(old);
}
static int64_t intern(int n, int gp, int gc, uint64_t *b, int *isnew) {
    if ((uint64_t)ns * 2 >= hcap) rehash();
    uint64_t hv = hsh(n, gp, gc, b);
    uint64_t h = hv & (hcap - 1);
    while (HT[h] >= 0) {
        St *s = &S[HT[h]];
        if (s->hash == hv && s->n == n && s->gp == gp && s->gc == gc && !memcmp(s->bits, b, 8 * NB)) { *isnew = 0; return HT[h]; }
        h = (h + 1) & (hcap - 1);
    }
    if (ns == scap) { scap = scap ? 2 * scap : 1 << 16; S = realloc(S, sizeof(St) * scap); }
    S[ns].n = (uint8_t)n; S[ns].gp = (uint8_t)gp; S[ns].gc = (uint8_t)gc; S[ns].hash = hv;
    S[ns].bits = malloc(8 * NB); memcpy(S[ns].bits, b, 8 * NB);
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
    NB = ((int64_t)A * A + 63) / 64;
    uint64_t *buf = malloc(8 * NB);
    /* start state: n = 0, empty set (marked by n) */
    memset(buf, 0, 8 * NB);
    int isnew;
    intern(0, 0, 0, buf, &isnew);
    int64_t done = 0;
    /* dead state is index -1 in trans */
    while (done < ns) {
        int64_t v = done++;
        if ((int64_t)(16 * ns) > tcap) { tcap = 32 * ns + 1024; trans = realloc(trans, 4 * tcap); }
        for (int g = 0; g < 16; g++) {
            memset(buf, 0, 8 * NB);
            int n = S[v].n, gp = S[v].gp, gc = S[v].gc;
            uint64_t *b = S[v].bits;
            int any = 0;
            if (n == 0) {
                for (int x = 0; x < A; x++) { SETB(buf, x); any = 1; }      /* pairs (0, x): cur only */
            } else if (n == 1) {
                for (int c = 0; c < A; c++) if (GETB(b, c))
                    for (int x = 0; x < A; x++) { SETB(buf, (int64_t)c * A + x); any = 1; }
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
        if (done % 20000 == 0) fprintf(stderr, "explored %lld of %lld raw states\n", (long long)done, (long long)ns);
    }
    fprintf(stderr, "raw states: %lld\n", (long long)ns);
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

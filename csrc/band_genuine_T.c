/* band_genuine restricted to the tight set (roadmap T.2, [SR cor:Tsearch]; 2026-12-12).

   As csrc/band_genuine.c, but a vertical step u -> u' (a band a, b, c) is allowed only if the band has a
   product cycle inside a given edge set T-hat of the strip product graph (the tight set of an eta = 0
   certificate, or a superset): a closed walk of length p in T-hat reading the band's column letters
   d_0 .. d_{p-1}.  T-hat walks are deterministic per letter (the letter fixes the target vertex), so the
   column DFS that enumerates successors carries, for every start vertex s of T-hat, the current vertex of
   the walk from s, drops s when it dies, prunes the branch when no start is alive, and at the end keeps
   the band if some walk is back at its start.  By [SR cor:Tsearch], with eta = 0 and T-hat containing T,
   a band of T is genuine at period p iff this restricted transfer returns to it with total excess 0.
   T-hat file (binary, little endian): int32 m, then m int32 src, m uint8 letter, m int32 dst (vertex ids
   0 .. n-1 of the product graph).
   build: cc -O3 -o bin/band_genuine_T csrc/band_genuine_T.c (-DBG_WORDS=2 for bin/band_genuine_T_w2)
   usage: [BG_LOG2HC=24] band_genuine_T WL THAT P QUERIES */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t WL[1 << 18];
static int P;
static int COL[16][4], BOT[64], CHI[16];

typedef unsigned __int128 u128;
#ifndef BG_WORDS
#define BG_WORDS 1          /* 128-bit words per state: p <= 32 * BG_WORDS (cc -DBG_WORDS=2 for p <= 64) */
#endif
#define PMAX (32 * BG_WORDS)
typedef struct { u128 w[BG_WORDS]; } st_t;
static inline int let(const st_t *u, int j) { return (int)((u->w[j >> 5] >> (4 * (j & 31))) & 15); }
static inline void setlet(st_t *u, int j, int x) { u->w[j >> 5] |= (u128)x << (4 * (j & 31)); }
static inline int steq(const st_t *a, const st_t *b) { for (int i = 0; i < BG_WORDS; i++) if (a->w[i] != b->w[i]) return 0; return 1; }
static int weight(const st_t *u) { int s = 0; for (int j = 0; j < P; j++) s += CHI[let(u, j)]; return s; }

/* hash set of states with index */
static st_t *HK; static int64_t *HV; static uint64_t HC; static int64_t NS;
static st_t *ST;              /* states by index */
static int64_t getidx(const st_t *k, int add) {
    uint64_t h = 0;
    for (int i = 0; i < BG_WORDS; i++) {
        uint64_t lo = (uint64_t)k->w[i], hi = (uint64_t)(k->w[i] >> 64);
        h = ((h ^ lo ^ (hi * 0xC2B2AE3D27D4EB4FULL)) * 0x9E3779B97F4A7C15ULL);
    }
    h &= HC - 1;
    while (HV[h] >= 0) { if (steq(&HK[h], k)) return HV[h]; h = (h + 1) & (HC - 1); }
    if (!add) return -1;
    HK[h] = *k; HV[h] = NS; ST[NS] = *k; return NS++;
}

static int top_[PMAX], d_[PMAX];
static st_t *outs; static int nouts;
/* T-hat: adjacency by source vertex, (letter, target) pairs */
static int32_t NV, *TOFF, *TDST; static uint8_t *TLET;
static int32_t *STARTS, NSTART;
static int32_t *ALIVE[PMAX + 1], *CUR[PMAX + 1]; static int32_t NAL[PMAX + 1];
static inline int32_t tnext(int32_t v, int d) {
    for (int32_t e = TOFF[v]; e < TOFF[v + 1]; e++) if (TLET[e] == d) return TDST[e];
    return -1;
}
static void rec(int j, st_t v) {
    if (j == P) {
        if (!WL[(d_[P - 2] << 12) | (d_[P - 1] << 6) | d_[0]]) return;
        if (!WL[(d_[P - 1] << 12) | (d_[0] << 6) | d_[1]]) return;
        int ok = 0;
        for (int32_t i = 0; i < NAL[P]; i++) if (CUR[P][i] == ALIVE[P][i]) { ok = 1; break; }
        if (!ok) return;
        outs[nouts++] = v;
        return;
    }
    for (int x = 0; x < 4; x++) {
        int d = COL[top_[j]][x];
        d_[j] = d;
        if (j >= 2 && !WL[(d_[j - 2] << 12) | (d_[j - 1] << 6) | d]) continue;
        int32_t n = 0;
        for (int32_t i = 0; i < NAL[j]; i++) {
            int32_t t = tnext(CUR[j][i], d);
            if (t >= 0) { ALIVE[j + 1][n] = ALIVE[j][i]; CUR[j + 1][n] = t; n++; }
        }
        if (!n) continue;
        NAL[j + 1] = n;
        st_t w = v; setlet(&w, j, BOT[d]);
        rec(j + 1, w);
    }
}
static int succ(const st_t *u) {
    for (int j = 0; j < P; j++) top_[j] = let(u, j);
    nouts = 0; NAL[0] = NSTART;
    for (int32_t i = 0; i < NSTART; i++) { ALIVE[0][i] = STARTS[i]; CUR[0][i] = STARTS[i]; }
    st_t z; memset(&z, 0, sizeof z); rec(0, z); return nouts;
}
static st_t parse(const char *s) {
    st_t u; memset(&u, 0, sizeof u);
    int n = (int)strlen(s);
    for (int i = 0; i < n; i++) { char c = s[n - 1 - i]; setlet(&u, i, c <= '9' ? c - '0' : (c | 32) - 'a' + 10); }
    return u;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: band_genuine_T WL THAT P QUERIES\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(WL, 1, sizeof WL, f) != sizeof WL) { fprintf(stderr, "bad WL\n"); return 2; }
    fclose(f);
    {   /* T-hat */
        FILE *g = fopen(argv[2], "rb");
        int32_t m;
        if (!g || fread(&m, 4, 1, g) != 1) { fprintf(stderr, "bad THAT\n"); return 2; }
        int32_t *s = malloc(4 * (size_t)m), *t = malloc(4 * (size_t)m); uint8_t *l = malloc(m);
        if (fread(s, 4, m, g) != (size_t)m || fread(l, 1, m, g) != (size_t)m || fread(t, 4, m, g) != (size_t)m) { fprintf(stderr, "short THAT\n"); return 2; }
        fclose(g);
        NV = 0;
        for (int32_t e = 0; e < m; e++) { if (s[e] + 1 > NV) NV = s[e] + 1; if (t[e] + 1 > NV) NV = t[e] + 1; }
        TOFF = calloc((size_t)NV + 1, 4); TDST = malloc(4 * (size_t)m); TLET = malloc(m);
        for (int32_t e = 0; e < m; e++) TOFF[s[e] + 1]++;
        for (int32_t v = 0; v < NV; v++) TOFF[v + 1] += TOFF[v];
        int32_t *pos = malloc(4 * (size_t)NV); memcpy(pos, TOFF, 4 * (size_t)NV);
        for (int32_t e = 0; e < m; e++) { int32_t k = pos[s[e]]++; TDST[k] = t[e]; TLET[k] = l[e]; }
        STARTS = malloc(4 * (size_t)NV); NSTART = 0;
        for (int32_t v = 0; v < NV; v++) if (TOFF[v + 1] > TOFF[v]) STARTS[NSTART++] = v;
        for (int j = 0; j <= PMAX; j++) { ALIVE[j] = malloc(4 * (size_t)NSTART); CUR[j] = malloc(4 * (size_t)NSTART); }
        free(s); free(t); free(l); free(pos);
        fprintf(stderr, "T-hat: %d edges, %d vertices, %d starts\n", m, NV, NSTART);
    }
    argv++; argc--;
    P = atoi(argv[2]);
    if (P < 3 || P > PMAX) { fprintf(stderr, "need 3 <= P <= %d (BG_WORDS)\n", PMAX); return 2; }
    for (int p = 0; p < 16; p++) {
        for (int x = 0; x < 4; x++)
            COL[p][x] = (p & 1) | (p & 2) | ((x & 1) << 2) | (((p >> 2) & 1) << 3) | (((p >> 3) & 1) << 4) | (((x >> 1) & 1) << 5);
        int a = (p >> 1) & 1, b = (p >> 3) & 1;
        CHI[p] = (a && b) ? 1 : (!a && !b) ? -1 : 0;
    }
    for (int d = 0; d < 64; d++)
        BOT[d] = ((d >> 1) & 1) | (((d >> 2) & 1) << 1) | (((d >> 4) & 1) << 2) | (((d >> 5) & 1) << 3);
    outs = malloc(sizeof(st_t) * (1 << 20));
    HC = 1ULL << (getenv("BG_LOG2HC") ? atoi(getenv("BG_LOG2HC")) : 24);   /* hash capacity (states <= HC/2) */ HK = malloc(sizeof(st_t) * HC); HV = malloc(8 * HC); ST = malloc(sizeof(st_t) * HC);
    FILE *q = fopen(argv[3], "r");
    char su[160], sv[160];
    while (fscanf(q, "%159s %159s", su, sv) == 2) {
        st_t uu = parse(su), vv = parse(sv);
        for (uint64_t i = 0; i < HC; i++) HV[i] = -1;
        NS = 0;
        getidx(&vv, 1);
        /* BFS reachable set, with adjacency stored as lists */
        int64_t cap = 1 << 20, ne = 0;
        int64_t *eoff = malloc(8 * (HC / 2 + 1)); int64_t *eto = malloc(8 * cap);
        int64_t head = 0, overflow = 0;
        while (head < NS) {
            if (NS > (int64_t)(HC / 2) - 4096) { overflow = 1; break; }
            st_t s = ST[head];
            eoff[head] = ne;
            int k = succ(&s);
            for (int i = 0; i < k; i++) {
                int64_t t = getidx(&outs[i], 1);
                if (ne == cap) { cap *= 2; eto = realloc(eto, 8 * cap); }
                eto[ne++] = t;
            }
            head++;
        }
        eoff[head] = ne;
        /* the return may be to u shifted by j columns: the configuration's lattice is then spanned by
           (p, 0) and a slanted vector (j, height), still doubly periodic (the transfer commutes with shifts) */
        int64_t ui = -1, uidx[PMAX];
        for (int j = 0; j < P; j++) {
            st_t r; memset(&r, 0, sizeof r);
            for (int i = 0; i < P; i++) setlet(&r, i, let(&uu, (i + j) % P));
            uidx[j] = getidx(&r, 0);
            if (uidx[j] >= 0 && ui < 0) ui = uidx[j];
        }
        if (overflow) { printf("%s %s reach>%lld overflow\n", su, sv, (long long)NS); free(eoff); free(eto); continue; }
        if (ui < 0) { printf("%s %s reach=%lld unreachable\n", su, sv, (long long)NS); free(eoff); free(eto); continue; }
        /* longest paths from v (index 0); positive cycle if no convergence within NS+1 sweeps */
        int64_t *dist = malloc(8 * NS);
        for (int64_t i = 0; i < NS; i++) dist[i] = INT64_MIN / 2;
        dist[0] = 0;
        int conv = 0;
        for (int64_t sw = 0; sw <= NS; sw++) {
            int64_t ch = 0;
            for (int64_t s = 0; s < NS; s++) {
                if (dist[s] == INT64_MIN / 2) continue;
                int64_t c = dist[s] + weight(&ST[s]);
                for (int64_t e = eoff[s]; e < eoff[s + 1]; e++) if (c > dist[eto[e]]) { dist[eto[e]] = c; ch++; }
            }
            if (!ch) { conv = 1; break; }
        }
        if (!conv) printf("%s %s reach=%lld positive\n", su, sv, (long long)NS);
        else {
            int64_t best = INT64_MIN; int bj = -1;
            for (int j = 0; j < P; j++)
                if (uidx[j] >= 0 && dist[uidx[j]] > INT64_MIN / 2 && dist[uidx[j]] + weight(&uu) > best) { best = dist[uidx[j]] + weight(&uu); bj = j; }
            int64_t tot = best;
            if (bj <= 0) printf("%s %s reach=%lld %s (cycle weight %lld)\n", su, sv, (long long)NS, tot == 0 ? "genuine" : "not", (long long)tot);
            else printf("%s %s reach=%lld %s (cycle weight %lld) shift %d\n", su, sv, (long long)NS, tot == 0 ? "genuine" : "not", (long long)tot, bj);
        }
        fflush(stdout);
        free(dist); free(eoff); free(eto);
    }
    return 0;
}

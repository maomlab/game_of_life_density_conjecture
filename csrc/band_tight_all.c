/* Every genuine band of the tight set at one horizontal period (roadmap T.2, [SR cor:Tsearch]; 2026-12-12).

   T-hat is an edge set of the strip product graph (the tight set of an eta = 0 certificate, or a
   superset), deterministic per letter (a vertex and a column letter fix the target).  A band of period p
   (rows a, b, c, cyclic) lies in T-hat if T-hat has a closed walk of length p reading its column letters.
   By [SR cor:Tsearch], with eta = 0 and T-hat containing T, a band of T is genuine at period p iff the
   vertical transfer restricted to such bands returns to it with total excess 0.  Every step of that
   restricted transfer is itself a T-hat band, so at period p its whole graph is known once the closed
   walks of length p are enumerated:

     1. depth-first enumeration of the closed walks of length p of T-hat from their least vertex (branches
        that cannot return to it in the steps left are cut by reverse breadth-first distances); each gives a
        band (u, v) = ((a, b), (b, c)); u and v are reduced to their least rotation (the transfer commutes
        with horizontal shifts, so a cycle of reduced row pairs is a doubly periodic configuration on a
        possibly slanted lattice);
     2. the graph on reduced row pairs with these bands as edges, weight of an edge u -> v = excess of the
        lower row of u (as in band_genuine.c), longest-path potentials pi by Bellman-Ford from 0 everywhere
        (a positive cycle would contradict the sector bound and is reported);
     3. a band is genuine iff its edge is tight (pi(u) + w(u) = pi(v)) and lies in a strongly connected
        component of the tight subgraph (an edge on a cycle of tight edges): that is exactly an edge on a
        cycle of total weight 0;
     4. a second enumeration marks the T-hat edges of every closed walk whose band is genuine.

   Output: counts on stdout, and a byte per T-hat edge (1 = on a genuine band of period p) to OUT.
   T-hat file (binary, little endian): int32 m, then m int32 src, m uint8 letter, m int32 dst.
   Bands of period <= 32 * BG_WORDS (compile with -DBG_WORDS=2 for p <= 64).
   build: cc -O3 -o bin/band_tight_all csrc/band_tight_all.c (and -DBG_WORDS=2 / 3 for bin/band_tight_all_w2 / _w3)
   Bonus (2026-12-12, F.1 [SR def:kappa]): with BG_BONUS_WL (a 2^18-byte table, 1 = window in X, indexed
   l << 12 | m << 6 | r by column letters) and BG_BONUS_B = b, the weight of a band is b * (excess of row b)
   + (number of its windows in X), the integer form of chi + (1/b) 1[X]; use with the T-hat of a bonus
   certificate (search/strip_group_cert.py BONUS_*).  The two row pairs of a band are reduced separately,
   so the bonus, which depends on their alignment, is kept per band edge as the maximum over its walks,
   and a walk marks its T-hat edges only if its own weight is tight.  Without the variables the weights
   are those above.
   BG_DUMP=FILE: one genuine vertical cycle (the genuine band with the most bonus, then a shortest path
   back through tight edges of its component), as P and the row pairs in order, one per line, P hex
   letters each (bit 0 upper row gen 0, bit 1 lower row gen 0, bit 2 upper gen 1, bit 3 lower gen 1;
   each reduced to its least rotation: search/band_dump_check.py realigns them and checks the rule).
   BG_DUMP_CLS=C.bin (int16 per T-hat edge, a class index or -1): instead, for every class index k met on a
   genuine band, the first such band, written to FILE.k in the same format.
   usage: [BG_LOG2HC=24 BG_LOG2EC=24] [BG_BONUS_WL=X.bin BG_BONUS_B=b] [BG_DUMP=FILE [BG_DUMP_CLS=C.bin]]
          band_tight_all THAT P OUT */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
#ifndef BG_WORDS
#define BG_WORDS 1
#endif
#define PMAX (32 * BG_WORDS)
typedef struct { u128 w[BG_WORDS]; } st_t;
static inline int let(const st_t *u, int j) { return (int)((u->w[j >> 5] >> (4 * (j & 31))) & 15); }
static inline void setlet(st_t *u, int j, int x) { u->w[j >> 5] |= (u128)x << (4 * (j & 31)); }
static inline int stcmp(const st_t *a, const st_t *b) {
    for (int i = BG_WORDS - 1; i >= 0; i--) { if (a->w[i] != b->w[i]) return a->w[i] < b->w[i] ? -1 : 1; }
    return 0;
}
static int P;
static int CHI[16], TOP[64], BOT[64];

/* T-hat */
static int32_t M, NV, *TOFF, *TDST, *TEID; static uint8_t *TLET;

/* reduced row pairs: hash set */
static st_t *HK; static int64_t *HV; static uint64_t HC; static int64_t NS; static st_t *ST;
static uint64_t hst(const st_t *k) {
    uint64_t h = 0;
    for (int i = 0; i < BG_WORDS; i++) {
        uint64_t lo = (uint64_t)k->w[i], hi = (uint64_t)(k->w[i] >> 64);
        h = ((h ^ lo ^ (hi * 0xC2B2AE3D27D4EB4FULL)) * 0x9E3779B97F4A7C15ULL);
    }
    return h;
}
static int64_t getidx(const st_t *k, int add) {
    uint64_t h = hst(k) & (HC - 1);
    while (HV[h] >= 0) { if (!stcmp(&HK[h], k)) return HV[h]; h = (h + 1) & (HC - 1); }
    if (!add) return -1;
    if ((uint64_t)NS >= HC / 2) { fprintf(stderr, "state table full (BG_LOG2HC)\n"); exit(3); }
    HK[h] = *k; HV[h] = NS; ST[NS] = *k; return NS++;
}
/* bands = edges (u index, v index): hash set of pairs */
static int64_t *EU, *EV; static uint64_t EC; static int64_t NE; static int64_t *EH;
static int64_t getedge(int64_t u, int64_t v, int add) {
    uint64_t h = (((uint64_t)u * 0x9E3779B97F4A7C15ULL) ^ ((uint64_t)v * 0xC2B2AE3D27D4EB4FULL)) & (EC - 1);
    while (EH[h] >= 0) { int64_t e = EH[h]; if (EU[e] == u && EV[e] == v) return e; h = (h + 1) & (EC - 1); }
    if (!add) return -1;
    if ((uint64_t)NE >= EC / 2) { fprintf(stderr, "band table full (BG_LOG2EC)\n"); exit(3); }
    EH[h] = NE; EU[NE] = u; EV[NE] = v; return NE++;
}

static st_t rot(const st_t *u, int j) { st_t r; memset(&r, 0, sizeof r); for (int i = 0; i < P; i++) setlet(&r, i, let(u, (i + j) % P)); return r; }
static st_t reduce(const st_t *u) { st_t b = *u; for (int j = 1; j < P; j++) { st_t r = rot(u, j); if (stcmp(&r, &b) < 0) b = r; } return b; }
static int weight(const st_t *u) { int s = 0; for (int j = 0; j < P; j++) s += CHI[let(u, j)]; return s; }

static int d_[PMAX]; static int32_t path_[PMAX];
static uint8_t *XWL; static int64_t BB = 1; static int64_t *WE; static int64_t *PI_;
static int64_t walk_weight(int64_t ui) {        /* b * (excess of row b) + windows of the band in X */
    int64_t ww = BB * (int64_t)weight(&ST[ui]);
    if (XWL) for (int j = 0; j < P; j++) ww += XWL[(d_[(j + P - 1) % P] << 12) | (d_[j] << 6) | d_[(j + 1) % P]];
    return ww;
}
static int32_t *DIST;
static int mode; static uint8_t *GEN; static uint8_t *MARK; static int64_t nwalks;
static int16_t *DCLS; static int64_t *DUMPE; static int NDC;
static void band_of_walk(int64_t *ui, int64_t *vi, int add) {
    st_t u, v; memset(&u, 0, sizeof u); memset(&v, 0, sizeof v);
    for (int j = 0; j < P; j++) { setlet(&u, j, TOP[d_[j]]); setlet(&v, j, BOT[d_[j]]); }
    st_t ru = reduce(&u), rv = reduce(&v);
    *ui = getidx(&ru, add); *vi = getidx(&rv, add);
}
static void dfs(int32_t s, int32_t v, int j) {
    if (j == P) {
        if (v != s) return;
        nwalks++;
        int64_t ui, vi;
        if (mode == 0) {
            band_of_walk(&ui, &vi, 1);
            int64_t e = getedge(ui, vi, 1), ww = walk_weight(ui);
            if (ww > WE[e]) WE[e] = ww;
        } else {
            band_of_walk(&ui, &vi, 0);
            int64_t e = getedge(ui, vi, 0);
            if (e >= 0 && GEN[e] && PI_[ui] + walk_weight(ui) == PI_[vi]) {
                for (int i = 0; i < P; i++) MARK[path_[i]] = 1;
                if (DCLS) for (int i = 0; i < P; i++) { int k = DCLS[path_[i]]; if (k >= 0 && DUMPE[k] < 0) DUMPE[k] = e; }
            }
        }
        return;
    }
    for (int32_t k = TOFF[v]; k < TOFF[v + 1]; k++) {
        int32_t x = TDST[k];
        if (x < s || DIST[x] > P - (j + 1)) continue;   /* least-vertex rule; cannot return in time */
        d_[j] = TLET[k]; path_[j] = TEID[k];
        dfs(s, x, j + 1);
    }
}
/* reverse breadth-first distances to s inside the vertices >= s, up to P (DIST = P + 1 elsewhere) */
static int32_t *ROFF, *RSRC, *QU, NTOUCH; 
static void prep(int32_t s) {
    for (int32_t i = 0; i < NTOUCH; i++) DIST[QU[i]] = P + 1;
    int32_t h = 0; NTOUCH = 0;
    DIST[s] = 0; QU[NTOUCH++] = s;
    while (h < NTOUCH) {
        int32_t y = QU[h++];
        if (DIST[y] >= P) continue;
        for (int32_t k = ROFF[y]; k < ROFF[y + 1]; k++) {
            int32_t x = RSRC[k];
            if (x < s || DIST[x] <= P) continue;
            DIST[x] = DIST[y] + 1; QU[NTOUCH++] = x;
        }
    }
}
static void all_walks(void) { for (int32_t v = 0; v < NV; v++) { prep(v); dfs(v, v, 0); } }

static int64_t *DUMP_TOFF, *DUMP_TTO, *DUMP_COMP, *DUMP_W, DUMP_NS;
/* one vertical cycle through band edge `best` (EU -> EV): a shortest tight path EV -> ... -> EU in its component */
static void dump_band(int64_t best, const char *fname) {
    int64_t NS = DUMP_NS, *toff = DUMP_TOFF, *tto = DUMP_TTO, *comp = DUMP_COMP;
    int64_t bb = WE[best] - BB * DUMP_W[EU[best]];
    int64_t a = EU[best], z = EV[best];
    int64_t *par = malloc(8 * NS); for (int64_t i = 0; i < NS; i++) par[i] = -2;
    int64_t *qq = malloc(8 * NS), qh2 = 0, qt2 = 0; qq[qt2++] = z; par[z] = -1;
    while (qh2 < qt2 && par[a] == -2) {
        int64_t x = qq[qh2++];
        for (int64_t k = toff[x]; k < toff[x + 1]; k++) { int64_t y = tto[k]; if (comp[y] == comp[x] && par[y] == -2) { par[y] = x; qq[qt2++] = y; } }
    }
    FILE *fd = fopen(fname, "w");
    int64_t *path = malloc(8 * (NS + 1)), np_ = 0;
    if (a == z) path[np_++] = a;
    else { for (int64_t x = a; x != -1; x = par[x]) path[np_++] = x; }   /* a <- ... <- z */
    fprintf(fd, "%d %lld %lld\n", P, (long long)np_, (long long)bb);
    for (int64_t i = np_ - 1; i >= 0; i--) { for (int j = 0; j < P; j++) fprintf(fd, "%x", let(&ST[path[i]], j)); fprintf(fd, "\n"); }
    fclose(fd); free(par); free(qq); free(path);
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: band_tight_all THAT P OUT\n"); return 2; }
    P = atoi(argv[2]);
    if (P < 1 || P > PMAX) { fprintf(stderr, "need 1 <= P <= %d\n", PMAX); return 2; }
    for (int p = 0; p < 16; p++) { int a = (p >> 1) & 1, b = (p >> 3) & 1; CHI[p] = (a && b) ? 1 : (!a && !b) ? -1 : 0; }
    for (int d = 0; d < 64; d++) {
        /* column letter bit (r + 1) + 3 t; row-pair letter bit r' + 2 t (r' = 0 upper, 1 lower) */
        TOP[d] = ((d >> 0) & 1) | (((d >> 1) & 1) << 1) | (((d >> 3) & 1) << 2) | (((d >> 4) & 1) << 3);
        BOT[d] = ((d >> 1) & 1) | (((d >> 2) & 1) << 1) | (((d >> 4) & 1) << 2) | (((d >> 5) & 1) << 3);
    }
    FILE *g = fopen(argv[1], "rb");
    if (!g || fread(&M, 4, 1, g) != 1) { fprintf(stderr, "bad THAT\n"); return 2; }
    int32_t *s = malloc(4 * (size_t)M), *t = malloc(4 * (size_t)M); uint8_t *l = malloc(M);
    if (fread(s, 4, M, g) != (size_t)M || fread(l, 1, M, g) != (size_t)M || fread(t, 4, M, g) != (size_t)M) { fprintf(stderr, "short THAT\n"); return 2; }
    fclose(g);
    NV = 0;
    for (int32_t e = 0; e < M; e++) { if (s[e] + 1 > NV) NV = s[e] + 1; if (t[e] + 1 > NV) NV = t[e] + 1; }
    TOFF = calloc((size_t)NV + 1, 4); TDST = malloc(4 * (size_t)M); TLET = malloc(M); TEID = malloc(4 * (size_t)M);
    for (int32_t e = 0; e < M; e++) TOFF[s[e] + 1]++;
    for (int32_t v = 0; v < NV; v++) TOFF[v + 1] += TOFF[v];
    int32_t *pos = malloc(4 * (size_t)NV); memcpy(pos, TOFF, 4 * (size_t)NV);
    for (int32_t e = 0; e < M; e++) { int32_t k = pos[s[e]]++; TDST[k] = t[e]; TLET[k] = l[e]; TEID[k] = e; }
    ROFF = calloc((size_t)NV + 1, 4); RSRC = malloc(4 * (size_t)M); QU = malloc(4 * (size_t)NV + 4);
    for (int32_t e = 0; e < M; e++) ROFF[t[e] + 1]++;
    for (int32_t v = 0; v < NV; v++) ROFF[v + 1] += ROFF[v];
    memcpy(pos, ROFF, 4 * (size_t)NV);
    for (int32_t e = 0; e < M; e++) RSRC[pos[t[e]]++] = s[e];
    DIST = malloc(4 * (size_t)NV); for (int32_t v = 0; v < NV; v++) DIST[v] = P + 1; NTOUCH = 0;
    HC = 1ULL << (getenv("BG_LOG2HC") ? atoi(getenv("BG_LOG2HC")) : 24);
    EC = 1ULL << (getenv("BG_LOG2EC") ? atoi(getenv("BG_LOG2EC")) : 24);
    HK = malloc(sizeof(st_t) * HC); HV = malloc(8 * HC); ST = malloc(sizeof(st_t) * (HC / 2));
    EU = malloc(8 * (EC / 2)); EV = malloc(8 * (EC / 2)); EH = malloc(8 * EC);
    for (uint64_t i = 0; i < HC; i++) HV[i] = -1;
    for (uint64_t i = 0; i < EC; i++) EH[i] = -1;
    WE = malloc(8 * (EC / 2)); for (uint64_t i = 0; i < EC / 2; i++) WE[i] = INT64_MIN;
    if (getenv("BG_BONUS_WL")) {
        FILE *fx = fopen(getenv("BG_BONUS_WL"), "rb"); XWL = malloc(1 << 18);
        if (!fx || fread(XWL, 1, 1 << 18, fx) != (1 << 18)) { fprintf(stderr, "bad BG_BONUS_WL\n"); return 2; }
        fclose(fx);
        BB = getenv("BG_BONUS_B") ? atoll(getenv("BG_BONUS_B")) : 1;
    }

    mode = 0; nwalks = 0;
    all_walks();
    fprintf(stderr, "p=%d: %lld closed walks, %lld reduced row pairs, %lld bands\n", P, (long long)nwalks, (long long)NS, (long long)NE);

    /* longest-path potentials from 0 everywhere */
    int64_t *pi = calloc(NS, 8);
    int64_t *w = malloc(8 * NS);
    for (int64_t i = 0; i < NS; i++) w[i] = weight(&ST[i]);
    /* queue-based relaxation (SPFA): every state starts in the queue; a state relaxed more than NS times
       means a positive cycle */
    int64_t *aoff = calloc(NS + 1, 8), *ato = malloc(8 * (NE + 1)), *awt = malloc(8 * (NE + 1));
    for (int64_t e = 0; e < NE; e++) aoff[EU[e] + 1]++;
    for (int64_t i = 0; i < NS; i++) aoff[i + 1] += aoff[i];
    { int64_t *ap = malloc(8 * (NS + 1)); memcpy(ap, aoff, 8 * (NS + 1)); for (int64_t e = 0; e < NE; e++) { int64_t k = ap[EU[e]]++; ato[k] = EV[e]; awt[k] = WE[e]; } free(ap); }
    int64_t *q = malloc(8 * (NS + 1)), qh = 0, qt = 0, qn = NS + 1;
    uint8_t *inq = malloc(NS); int32_t *cnt = calloc(NS, 4);
    for (int64_t i = 0; i < NS; i++) { q[qt++] = i; inq[i] = 1; }
    int conv = 1;
    while (qh != qt) {
        int64_t u = q[qh]; qh = (qh + 1) % qn; inq[u] = 0;
        for (int64_t k = aoff[u]; k < aoff[u + 1]; k++) {
            int64_t v = ato[k], c = pi[u] + awt[k];
            if (c > pi[v]) {
                pi[v] = c;
                if (!inq[v]) { if (++cnt[v] > NS) { conv = 0; qh = qt; break; } q[qt] = v; qt = (qt + 1) % qn; inq[v] = 1; }
            }
        }
    }
    free(q); free(inq); free(cnt); free(aoff); free(ato); free(awt);
    if (!conv) { printf("p=%d positive cycle (contradicts the sector bound)\n", P); return 1; }
    /* tight subgraph, SCCs (iterative Tarjan) */
    int64_t *toff = calloc(NS + 1, 8), *tto = malloc(8 * (NE + 1)), nt = 0;
    for (int64_t e = 0; e < NE; e++) if (pi[EU[e]] + WE[e] == pi[EV[e]]) toff[EU[e] + 1]++;
    for (int64_t i = 0; i < NS; i++) toff[i + 1] += toff[i];
    int64_t *tp = malloc(8 * NS); memcpy(tp, toff, 8 * NS);
    for (int64_t e = 0; e < NE; e++) if (pi[EU[e]] + WE[e] == pi[EV[e]]) { tto[tp[EU[e]]++] = EV[e]; nt++; }
    int64_t *idx = malloc(8 * NS), *low = malloc(8 * NS), *comp = malloc(8 * NS), *stk = malloc(8 * NS), *cs = malloc(8 * NS), *it = malloc(8 * NS);
    uint8_t *on = calloc(NS, 1);
    for (int64_t i = 0; i < NS; i++) idx[i] = -1;
    int64_t counter = 0, sp = 0, nc = 0;
    for (int64_t r = 0; r < NS; r++) {
        if (idx[r] >= 0) continue;
        int64_t csp = 0; cs[csp++] = r; idx[r] = low[r] = counter++; stk[sp++] = r; on[r] = 1; it[r] = toff[r];
        while (csp) {
            int64_t v = cs[csp - 1];
            if (it[v] < toff[v + 1]) {
                int64_t x = tto[it[v]++];
                if (idx[x] < 0) { idx[x] = low[x] = counter++; stk[sp++] = x; on[x] = 1; it[x] = toff[x]; cs[csp++] = x; }
                else if (on[x] && idx[x] < low[v]) low[v] = idx[x];
            } else {
                if (low[v] == idx[v]) { int64_t x; do { x = stk[--sp]; on[x] = 0; comp[x] = nc; } while (x != v); nc++; }
                csp--;
                if (csp) { int64_t u = cs[csp - 1]; if (low[v] < low[u]) low[u] = low[v]; }
            }
        }
    }
    GEN = calloc(NE, 1);
    int64_t ngen = 0;
    for (int64_t e = 0; e < NE; e++) {
        int64_t u = EU[e], v = EV[e];
        if (pi[u] + WE[e] == pi[v] && comp[u] == comp[v]) { GEN[e] = 1; ngen++; }
    }
    DUMP_TOFF = toff; DUMP_TTO = tto; DUMP_COMP = comp; DUMP_W = w; DUMP_NS = NS;
    if (getenv("BG_DUMP") && ngen && !getenv("BG_DUMP_CLS")) {
        int64_t best = -1, bb = INT64_MIN;
        for (int64_t e = 0; e < NE; e++) if (GEN[e]) { int64_t x = WE[e] - BB * w[EU[e]]; if (x > bb) { bb = x; best = e; } }
        dump_band(best, getenv("BG_DUMP"));
    }
    /* T-hat edges of genuine bands */
    if (getenv("BG_DUMP") && getenv("BG_DUMP_CLS")) {
        FILE *fc = fopen(getenv("BG_DUMP_CLS"), "rb");
        if (!fc) { fprintf(stderr, "cannot read %s\n", getenv("BG_DUMP_CLS")); return 2; }
        DCLS = malloc(2 * (size_t)M);
        if (fread(DCLS, 2, M, fc) != (size_t)M) { fprintf(stderr, "BG_DUMP_CLS: expected %d int16\n", M); return 2; }
        fclose(fc);
        NDC = 0; for (int32_t e = 0; e < M; e++) if (DCLS[e] + 1 > NDC) NDC = DCLS[e] + 1;
        DUMPE = malloc(8 * (size_t)(NDC + 1)); for (int k = 0; k <= NDC; k++) DUMPE[k] = -1;
    }
    MARK = calloc(M, 1);
    PI_ = pi;
    mode = 1; nwalks = 0;
    all_walks();
    int64_t ncov = 0;
    for (int32_t e = 0; e < M; e++) ncov += MARK[e];
    if (DCLS) {
        int nd = 0; char fn[4096];
        for (int k = 0; k < NDC; k++) if (DUMPE[k] >= 0) { snprintf(fn, sizeof fn, "%s.%d", getenv("BG_DUMP"), k); dump_band(DUMPE[k], fn); nd++; }
        fprintf(stderr, "BG_DUMP_CLS: %d of %d class indices dumped\n", nd, NDC);
    }
    printf("p=%d walks=%lld rowpairs=%lld bands=%lld tight=%lld genuine_bands=%lld covered_edges=%lld\n", P,
           (long long)nwalks, (long long)NS, (long long)NE, (long long)nt, (long long)ngen, (long long)ncov);
    FILE *o = fopen(argv[3], "wb"); fwrite(MARK, 1, M, o); fclose(o);
    return 0;
}

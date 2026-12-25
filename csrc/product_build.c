/* Compact product-graph builder for strip certificates (compute roadmap G.4, 2026-12-05).

   Same graph as gol_density.strips.build_product, in flat arrays: the window automaton (last two
   column letters) times the skeleton run on the top row pair times the run on the bottom row pair.
   Vertices: 0 = start, 1 = terminal; ('1', d0, k, kk); ('2u', d0, d1, k, kk); ('2c', b, c, k, kk).
   Edges: start -> '1' (first letter d0, no chi); '1' -> '2u' (second letter, no chi);
   '2u'/'2c' -> '2c' (a window (a, b, c) of W, chi of b); '2c' -> terminal.  Transitions into a
   skeleton reject state (-1 in the table) are dropped.  Then the part that cannot reach the
   terminal is trimmed (not with PRODUCT_NOTRIM set: the Lean export needs every reachable vertex).

   input files: WL (262144 bytes: WL[l<<12 | m<<6 | r]); TAB (int32 K, then int32 K*16 transitions,
   -1 = reject; state 0 = start).  Column letters use bit (r+1)+3t; top/bottom row-pair letters as
   in strips.top / strips.bot.
   output (binary): int64 nverts, int64 nedges, then int32 src[m], int32 dst[m], int8 kind[m]
   (0 step, 1 term), int32 k[m], int32 kk[m], uint8 c[m], int8 chi[m] (127 = none), and the vertex
   descriptors int8 vtype[n] (0 start, 1 terminal, 2 '1', 3 '2u', 4 '2c'), uint8 va[n], uint8 vb[n],
   int32 vk[n], int32 vkk[n].
   usage: product_build WL TAB OUT [EMIT]
   EMIT (2026-12-24, sea values [SG]): 262144 bytes like WL.  Every vertex reachable through WL is explored, but
   only the edges that read a window of EMIT are stored and written (no start, second-letter or terminal edges, no
   trimming): the part of the product a sea value needs, at a fraction of the memory. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t WL[1 << 18], EMIT[1 << 18];
static int emit = 0;
static int32_t K, *TAB;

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
static int chi_(int d) {
    int a = (d >> 1) & 1, b = (d >> 4) & 1;
    return (a && b) ? 1 : (!a && !b) ? -1 : 0;
}

/* vertex hash: key = type(3) | a(6) | b(6) | k | kk */
typedef struct { uint64_t key; int32_t id; } Slot;
static Slot *H; static uint64_t Hcap;
static int8_t *vtype; static uint8_t *va, *vb; static int32_t *vk, *vkk;
static int64_t nv, vcap;
static int64_t *queue; static int64_t qh, qt;

static uint64_t mkkey(int type, int a, int b, int64_t k, int64_t kk) {
    return ((uint64_t)type << 61) | ((uint64_t)a << 55) | ((uint64_t)b << 49) | ((uint64_t)k << 24) | (uint64_t)kk;
}
static void grow(void) {
    vcap = vcap ? 2 * vcap : 1 << 20;
    vtype = realloc(vtype, vcap); va = realloc(va, vcap); vb = realloc(vb, vcap);
    vk = realloc(vk, 4 * vcap); vkk = realloc(vkk, 4 * vcap); queue = realloc(queue, 8 * vcap);
}
static void rehash(void) {
    uint64_t oc = Hcap; Slot *old = H;
    Hcap = Hcap ? 2 * Hcap : 1 << 22;
    H = calloc(Hcap, sizeof(Slot));
    for (uint64_t i = 0; i < Hcap; i++) H[i].id = -1;
    for (uint64_t i = 0; i < oc; i++) if (old[i].id >= 0) {
        uint64_t h = (old[i].key * 0x9E3779B97F4A7C15ULL) & (Hcap - 1);
        while (H[h].id >= 0) h = (h + 1) & (Hcap - 1);
        H[h] = old[i];
    }
    free(old);
}
static int32_t vid(int type, int a, int b, int32_t k, int32_t kk) {
    if ((uint64_t)nv * 2 >= Hcap) rehash();
    uint64_t key = mkkey(type, a, b, k, kk);
    uint64_t h = (key * 0x9E3779B97F4A7C15ULL) & (Hcap - 1);
    while (H[h].id >= 0) { if (H[h].key == key) return H[h].id; h = (h + 1) & (Hcap - 1); }
    if (nv == INT32_MAX) { fprintf(stderr, "too many vertices\n"); exit(3); }
    if (nv == vcap) grow();
    H[h].key = key; H[h].id = (int32_t)nv;
    vtype[nv] = (int8_t)type; va[nv] = (uint8_t)a; vb[nv] = (uint8_t)b; vk[nv] = k; vkk[nv] = kk;
    queue[qt++] = nv;
    return (int32_t)nv++;
}

/* edges */
static int32_t *es, *et, *ek, *ekk; static int8_t *ekind, *echi; static uint8_t *ec;
static int64_t ne, ecap;
static void addedge(int32_t s, int32_t t, int kind, int32_t k, int32_t kk, int c, int chi) {
    if (ne == ecap) {
        ecap = ecap ? 2 * ecap : 1 << 22;
        es = realloc(es, 4 * ecap); et = realloc(et, 4 * ecap); ek = realloc(ek, 4 * ecap); ekk = realloc(ekk, 4 * ecap);
        ekind = realloc(ekind, ecap); echi = realloc(echi, ecap); ec = realloc(ec, ecap);
    }
    es[ne] = s; et[ne] = t; ekind[ne] = (int8_t)kind; ek[ne] = k; ekk[ne] = kk; ec[ne] = (uint8_t)c;
    echi[ne] = (int8_t)chi; ne++;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: product_build WL TAB OUT\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(WL, 1, sizeof WL, f) != sizeof WL) { fprintf(stderr, "bad WL\n"); return 2; }
    fclose(f);
    f = fopen(argv[2], "rb");
    if (!f || fread(&K, 4, 1, f) != 1) { fprintf(stderr, "bad TAB\n"); return 2; }
    TAB = malloc(4 * (size_t)K * 16);
    if (fread(TAB, 4, (size_t)K * 16, f) != (size_t)K * 16) { fprintf(stderr, "short TAB\n"); return 2; }
    fclose(f);
    if (K >= (1 << 24)) { fprintf(stderr, "K too large for the key\n"); return 2; }
    if (argc > 4) {
        f = fopen(argv[4], "rb");
        if (!f || fread(EMIT, 1, sizeof EMIT, f) != sizeof EMIT) { fprintf(stderr, "bad EMIT\n"); return 2; }
        fclose(f);
        emit = 1;
    }
    /* window structure: left letters with some window, and windows by (l, m) */
    uint8_t leftok[64] = {0}, pairok[64][64];
    memset(pairok, 0, sizeof pairok);
    for (int c = 0; c < (1 << 18); c++) if (WL[c]) { leftok[c >> 12] = 1; pairok[c >> 12][(c >> 6) & 63] = 1; }
    int TOP[64], BOT[64], CHI[64];
    for (int d = 0; d < 64; d++) { TOP[d] = top_(d); BOT[d] = bot_(d); CHI[d] = chi_(d); }
    vid(0, 0, 0, 0, 0); vid(1, 0, 0, 0, 0);
    qh = 2;                                   /* start and terminal are not expanded from the queue */
    for (int d0 = 0; d0 < 64; d0++) {
        if (!leftok[d0]) continue;
        int32_t k = TAB[TOP[d0]], kk = TAB[BOT[d0]];   /* state 0 row */
        if (k < 0 || kk < 0) continue;
        int32_t v = vid(2, d0, 0, k, kk);
        if (!emit) addedge(0, v, 0, 0, 0, d0, 127);
    }
    while (qh < qt) {
        int64_t v = queue[qh++];
        int type = vtype[v], a = va[v], b = vb[v]; int32_t k = vk[v], kk = vkk[v];
        if (type == 2) {                      /* '1': choose the second letter */
            for (int d1 = 0; d1 < 64; d1++) {
                if (!pairok[a][d1]) continue;
                int32_t k2 = TAB[(int64_t)k * 16 + TOP[d1]], kk2 = TAB[(int64_t)kk * 16 + BOT[d1]];
                if (k2 < 0 || kk2 < 0) continue;
                int32_t u = vid(3, a, d1, k2, kk2);
                if (!emit) addedge((int32_t)v, u, 0, k, kk, d1, 127);
            }
        } else if (type == 3 || type == 4) {  /* '2u' / '2c': a window (a, b, c) */
            int base = (a << 12) | (b << 6);
            for (int c = 0; c < 64; c++) {
                if (!WL[base | c]) continue;
                int32_t k2 = TAB[(int64_t)k * 16 + TOP[c]], kk2 = TAB[(int64_t)kk * 16 + BOT[c]];
                if (k2 < 0 || kk2 < 0) continue;
                int32_t u = vid(4, b, c, k2, kk2);
                if (!emit || EMIT[base | c]) addedge((int32_t)v, u, 0, k, kk, c, CHI[b]);
            }
            if (type == 4 && !emit) addedge((int32_t)v, 1, 1, k, kk, 0, 127);
        }
        if (qh % 4000000 == 0) fprintf(stderr, "expanded %lld of %lld vertices, %lld edges\n", (long long)qh, (long long)qt, (long long)ne);
    }
    fprintf(stderr, "reachable: %lld vertices, %lld edges\n", (long long)nv, (long long)ne);
    /* co-reachability to the terminal (reverse BFS) */
    int64_t *roff = calloc(nv + 1, 8), *radj = malloc(8 * ne), *pos = malloc(8 * nv);
    for (int64_t e = 0; e < ne; e++) roff[et[e] + 1]++;
    for (int64_t v = 0; v < nv; v++) roff[v + 1] += roff[v];
    memcpy(pos, roff, 8 * nv);
    for (int64_t e = 0; e < ne; e++) radj[pos[et[e]]++] = e;
    char *alive = calloc(nv, 1); int64_t *st = malloc(8 * nv), sp = 0;
    alive[1] = 1; st[sp++] = 1;
    if (emit || getenv("PRODUCT_NOTRIM")) { memset(alive, 1, nv); sp = 0; }   /* keep every reachable vertex */
    while (sp) {
        int64_t t = st[--sp];
        for (int64_t i = roff[t]; i < roff[t + 1]; i++) {
            int64_t s = es[radj[i]];
            if (!alive[s]) { alive[s] = 1; st[sp++] = s; }
        }
    }
    int64_t m2 = 0;
    for (int64_t e = 0; e < ne; e++) if (alive[es[e]] && alive[et[e]]) m2++;
    FILE *o = fopen(argv[3], "wb");
    fwrite(&nv, 8, 1, o); fwrite(&m2, 8, 1, o);
#define WRITE_SEL(arr, sz) do { for (int64_t e = 0; e < ne; e++) if (alive[es[e]] && alive[et[e]]) fwrite(&arr[e], sz, 1, o); } while (0)
    WRITE_SEL(es, 4); WRITE_SEL(et, 4); WRITE_SEL(ekind, 1); WRITE_SEL(ek, 4); WRITE_SEL(ekk, 4);
    WRITE_SEL(ec, 1); WRITE_SEL(echi, 1);
    fwrite(vtype, 1, nv, o); fwrite(va, 1, nv, o); fwrite(vb, 1, nv, o); fwrite(vk, 4, nv, o); fwrite(vkk, 4, nv, o);
    fclose(o);
    fprintf(stderr, "trimmed: %lld edges\n", (long long)m2);
    printf("%lld %lld\n", (long long)nv, (long long)m2);
    return 0;
}

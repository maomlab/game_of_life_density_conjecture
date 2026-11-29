/* HB, exactly, for every finite set inside a vertical strip (ROADMAP track B).

   Transposed version of hb_vper.c.  The strip has W = w + 2k + 2 columns: Q lives on the w central
   columns, the Life rule (both directions) is imposed on the k columns on each side as well (and on
   the w central ones), and the two outermost columns are free.  A configuration restricted to the
   strip is a walk over rows; an edge is a 3-row window across the strip (W columns of 6 bits: row r
   of generation t at bit r + 3 t), admissible at the middle row of every column 1 .. W-2; a state is
   a pair of rows.  Labels are Q on the central columns of the two rows of a state.  Edge weight:
   2 (#S - #D) in Q in the middle row, minus the cut edges in the middle row (including the edges
   from Q to the columns beside it) and between the middle row and the next.  HB holds for every
   finite Q in the strip iff no walk from an empty label to an empty label has positive weight.
   Imposing Life only on the strip is a relaxation: "holds" is a statement about every real
   configuration.  Labels are pruned at the middle row as in hb_violator_sat.

   Windows are not stored until they are known to lie on bi-infinite walks: every trimming round
   regenerates them by depth-first search and marks the row-pair keys (byte maps over 2^(4W)
   keys); the survivors are counted per 2-column prefix and then stored.  Generation and the
   Bellman-Ford passes are split over threads (HB_THREADS, default 4).  Racy int16 updates in a
   pass are harmless: a pass in which no thread writes reads constant values, so "stable" is exact.

   usage: hb_strip w k [MAXPASS [SCALE]]   (SCALE 4: control with constant 1/4, pruning off)
   W <= 7 (W = 7 needs about 1 GB of key maps plus 8 bytes per surviving window). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

static int P, SCALE = 2, PRUNE = 1, QW, QK, Q0, NT = 4;   /* P = W columns; Q on columns Q0 .. Q0+QW-1 */
static uint8_t adm[1 << 18];
static uint8_t nxt_n[4096], nxt_r[4096][64];              /* admissible next column after (c0, c1) */

static int life(int c, int n) { return n == 3 || (c && n == 2); }

static void build_adm(void) {
    for (int code = 0; code < (1 << 18); code++) {
        int a = (code >> 4) & 1, b = (code >> 13) & 1, na = 0, nb = 0;
        for (int k = 0; k < 9; k++) if (k != 4) { na += (code >> k) & 1; nb += (code >> (9 + k)) & 1; }
        adm[code] = (life(a, na) == b) && (life(b, nb) == a);
    }
}

/* window code at the middle column from columns r0 (left), r1 (centre), r2 (right) */
static int wcode(int r0, int r1, int r2) {
    int rows[3] = {r0, r1, r2}, code = 0;
    for (int dj = 0; dj < 3; dj++)
        for (int c = 0; c < 3; c++)
            for (int t = 0; t < 2; t++)
                if ((rows[dj] >> (c + 3 * t)) & 1) code |= 1 << (c + 3 * dj + 9 * t);
    return code;
}

static void build_next(void) {
    for (int a = 0; a < 64; a++)
        for (int b = 0; b < 64; b++) {
            int k = a * 64 + b, n = 0;
            for (int r = 0; r < 64; r++) if (adm[wcode(a, b, r)]) nxt_r[k][n++] = (uint8_t)r;
            nxt_n[k] = (uint8_t)n;
        }
}

static inline int rowof(uint64_t w, int j) { return (int)((w >> (6 * j)) & 63); }
static inline uint32_t colkey(uint64_t w, int lo) {   /* two rows from lo, across the columns: 4 bits per column */
    uint32_t k = 0;
    for (int j = 0; j < P; j++) {
        int r = rowof(w, j);
        k |= (uint32_t)(((r >> lo) & 3) | (((r >> (3 + lo)) & 3) << 2)) << (4 * j);
    }
    return k;
}

/* ---------- streaming generation ---------- */
enum { M_COUNT_ALL, M_MARK, M_STORE };
static uint8_t *alive, *Lm, *Rm;            /* byte maps over keys */
static uint64_t *words;
static size_t nwords;
static size_t *pref_cnt, *pref_off;         /* per 2-column prefix (4096) */

typedef struct { int mode, tid; size_t count, kept; } gen_t;

static void gen_rec(gen_t *T, int depth, uint64_t w, int c0, int c1, int prefix) {
    if (depth == P) {
        if (T->mode == M_COUNT_ALL) { T->count++; return; }
        uint32_t a = colkey(w, 0), b = colkey(w, 1);
        if (!alive[a] || !alive[b]) return;
        if (T->mode == M_MARK) { Lm[a] = 1; Rm[b] = 1; pref_cnt[prefix]++; T->kept++; }
        else words[pref_off[prefix]++] = w;
        return;
    }
    int k = c0 * 64 + c1;
    for (int i = 0; i < nxt_n[k]; i++) {
        int r = nxt_r[k][i];
        gen_rec(T, depth + 1, w | ((uint64_t)r << (6 * depth)), c1, r, prefix);
    }
}

static void *gen_thread(void *arg) {
    gen_t *T = arg;
    for (int prefix = T->tid; prefix < 4096; prefix += NT) {
        int c0 = prefix >> 6, c1 = prefix & 63;
        gen_rec(T, 2, (uint64_t)c0 | ((uint64_t)c1 << 6), c0, c1, prefix);
    }
    return NULL;
}

static size_t gen_all(int mode) {
    pthread_t th[256];
    gen_t T[256];
    for (int t = 0; t < NT; t++) { T[t] = (gen_t){mode, t, 0, 0}; pthread_create(&th[t], NULL, gen_thread, &T[t]); }
    size_t s = 0;
    for (int t = 0; t < NT; t++) { pthread_join(th[t], NULL); s += mode == M_COUNT_ALL ? T[t].count : T[t].kept; }
    return s;
}

/* ---------- Bellman-Ford on the labelled graph ---------- */
static int16_t *g;
static int32_t *kidx;
static int nlab;
static volatile int changed, diverged;
#define NEG (-30000)

typedef struct {
    int tid, ty[16];
    int16_t *src, *dst;
    long long relax;
} bf_t;

static void rec(bf_t *T, int q, int mid, int lab_l, int lab_r, int w) {
    if (q == QW) {
        int16_t s = __atomic_load_n(&T->src[lab_l], __ATOMIC_RELAXED);
        if (s == NEG) return;
        int c = s + w;
        T->relax++;
        if (c > __atomic_load_n(&T->dst[lab_r], __ATOMIC_RELAXED)) {
            if (c > 20000) { diverged = 1; c = 20000; }
            __atomic_store_n(&T->dst[lab_r], (int16_t)c, __ATOMIC_RELAXED);
            changed = 1;
        }
        return;
    }
    int m = (mid >> q) & 1, ty = T->ty[q];
    int lf = q > 0 ? (mid >> (q - 1)) & 1 : 0, rt = q < QW - 1 ? (mid >> (q + 1)) & 1 : 0;
    for (int up = 0; up < 2; up++)
        for (int dn = 0; dn < 2; dn++) {
            int n = up + dn + lf + rt;
            if (!PRUNE) { }
            else if (m) {
                if (ty == 1 && n < 4) continue;
                if (ty == 0 && n < 3) continue;
                if (ty == 2 && n < 2) continue;
            } else {
                if (ty == 1 && n == 4) continue;
                if (ty == 0 && n >= 3) continue;
                if (ty == 2 && n >= 2) continue;
            }
            int dw = (m != dn) ? -1 : 0;
            rec(T, q + 1, mid, lab_l | (up << (2 * q)) | (m << (2 * q + 1)), lab_r | (m << (2 * q)) | (dn << (2 * q + 1)), w + dw);
        }
}

static void *bf_thread(void *arg) {
    bf_t *T = arg;
    size_t lo = nwords * T->tid / NT, hi = nwords * (T->tid + 1) / NT;
    for (size_t i = lo; i < hi; i++) {
        uint64_t w = words[i];
        int32_t kl = kidx[colkey(w, 0)], kr = kidx[colkey(w, 1)];
        T->src = g + (size_t)kl * nlab;
        T->dst = g + (size_t)kr * nlab;
        for (int q = 0; q < QW; q++) {
            int r = rowof(w, Q0 + q), a = (r >> 1) & 1, b = (r >> 4) & 1;
            T->ty[q] = (a && b) ? 2 : (!a && !b) ? 1 : 0;
        }
        for (int mid = 0; mid < (1 << QW); mid++) {
            int w0 = 0;
            for (int q = 0; q < QW; q++)
                if ((mid >> q) & 1) w0 += T->ty[q] == 2 ? SCALE : T->ty[q] == 1 ? -SCALE : 0;
            for (int q = -1; q < QW; q++) {          /* horizontal edges q -- q+1, Q's neighbours outside are 0 */
                int l = q >= 0 ? (mid >> q) & 1 : 0, r = q + 1 < QW ? (mid >> (q + 1)) & 1 : 0;
                if (l != r) w0 -= 1;
            }
            rec(T, 0, mid, 0, 0, w0);
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: hb_strip w k [MAXPASS [SCALE]]\n"); return 1; }
    QW = atoi(argv[1]); QK = atoi(argv[2]);
    P = QW + 2 * QK + 2; Q0 = QK + 1;
    int maxpass = argc > 3 ? atoi(argv[3]) : 2000;
    if (argc > 4) SCALE = atoi(argv[4]);
    PRUNE = (SCALE == 2);
    if (getenv("HB_THREADS")) NT = atoi(getenv("HB_THREADS"));
    if (NT < 1) NT = 1;
    if (NT > 256) NT = 256;
    if (QW < 1 || P > 7) { fprintf(stderr, "need w >= 1 and w + 2k + 2 <= 7\n"); return 1; }
    build_adm();
    build_next();
    size_t nkeys = (size_t)1 << (4 * P);
    alive = malloc(nkeys); Lm = calloc(nkeys, 1); Rm = calloc(nkeys, 1);
    pref_cnt = calloc(4096, sizeof(size_t)); pref_off = calloc(4096, sizeof(size_t));
    memset(alive, 1, nkeys);
    size_t n_all = gen_all(M_COUNT_ALL), kept = n_all;
    fprintf(stderr, "strip w = %d, k = %d (%d columns): %zu windows\n", QW, QK, P, n_all);
    for (int round = 1;; round++) {                 /* trim to windows on bi-infinite walks */
        memset(Lm, 0, nkeys); memset(Rm, 0, nkeys); memset(pref_cnt, 0, 4096 * sizeof(size_t));
        size_t k = gen_all(M_MARK);                 /* windows kept at this round */
        size_t na = 0;
        int same = 1;
        for (size_t i = 0; i < nkeys; i++) {
            uint8_t v = Lm[i] & Rm[i];
            if (v != alive[i]) same = 0;
            alive[i] = v; na += v;
        }
        fprintf(stderr, "  trim round %d: %zu windows kept, %zu keys alive\n", round, k, na);
        kept = k;
        if (same) break;                            /* the kept set is closed: every key used is alive */
    }
    nwords = kept;
    words = malloc(nwords * sizeof(uint64_t) + 8);
    size_t off = 0;
    for (int p = 0; p < 4096; p++) { pref_off[p] = off; off += pref_cnt[p]; }
    gen_all(M_STORE);
    free(Lm); free(Rm);
    kidx = malloc(nkeys * sizeof(int32_t));
    int32_t nk = 0;
    for (size_t k = 0; k < nkeys; k++) kidx[k] = alive[k] ? nk++ : -1;
    free(alive);
    nlab = 1 << (2 * QW);
    g = malloc((size_t)nk * nlab * sizeof(int16_t));
    for (size_t i = 0; i < (size_t)nk * nlab; i++) g[i] = NEG;
    for (int32_t i = 0; i < nk; i++) g[(size_t)i * nlab] = 0;
    fprintf(stderr, "strip w = %d, k = %d (%d columns): %zu windows, %zu on bi-infinite walks, %d keys, %d labels per key (%.1f GB), %d threads\n",
            QW, QK, P, n_all, nwords, nk, nlab, (double)nk * nlab * 2 / 1e9, NT);
    int pass = 0;
    for (pass = 1; pass <= maxpass; pass++) {
        changed = 0;
        pthread_t th[256];
        bf_t T[256];
        for (int t = 0; t < NT; t++) { memset(&T[t], 0, sizeof(bf_t)); T[t].tid = t; pthread_create(&th[t], NULL, bf_thread, &T[t]); }
        long long relax = 0;
        for (int t = 0; t < NT; t++) { pthread_join(th[t], NULL); relax += T[t].relax; }
        fprintf(stderr, "  pass %d: %lld relaxations%s\n", pass, relax, changed ? "" : " (stable)");
        if (!changed || diverged) break;
    }
    int best = NEG;
    for (int32_t i = 0; i < nk; i++) if (g[(size_t)i * nlab] > best) best = g[(size_t)i * nlab];
    int holds = !diverged && changed == 0 && best <= 0;
    printf("hb_strip w = %d, k = %d: %zu windows, %zu on bi-infinite walks, %d keys; passes %d%s; best empty-to-empty weight %d; "
           "HB %s finite set in a strip of width %d (Life on %d more columns each side)\n", QW, QK, n_all, nwords, nk, pass,
           diverged ? " (diverged: a positive cycle)" : (changed ? " (not converged)" : ""), best,
           holds ? "HOLDS for every" : "FAILS for some (or undecided)", QW, QK);
    fflush(stdout);
    return holds ? 0 : 2;
}

/* HB, exactly, for every finite set inside a vertical strip: sparse version of hb_strip.c.

   Same test as hb_strip (see there); the windows are generated and trimmed the same way.  The
   potentials are kept only for reached (key, label) pairs, in a hash table per key, and the
   relaxations are driven by the reached source labels: a source label fixes Q on the upper and the
   middle row, so only the lower row varies, cell by cell under the pruning.  Passes are
   Gauss-Seidel and single-threaded.  For width 5 without margin (7 columns, 1024 labels per key),
   where the dense table of hb_strip would need about 47 GB.

   usage: hb_strip2 w k [MAXPASS [SCALE]]   env HB_THREADS (generation threads, default 4) */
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


/* ---------- sparse potentials ---------- */
#define NEG (-30000)

#define NEG (-30000)
typedef struct { uint32_t cap, n; uint16_t *lab; int16_t *val; } tab_t;
static tab_t *tabs;
static size_t total_entries;
static inline uint32_t hsh(uint32_t x) { x *= 0x9E3779B1u; return x ^ (x >> 15); }
static int16_t tab_get(const tab_t *t, uint16_t lab) {
    if (!t->cap) return NEG;
    uint32_t m = t->cap - 1, i = hsh(lab) & m;
    for (;;) {
        if (t->val[i] == NEG) return NEG;
        if (t->lab[i] == lab) return t->val[i];
        i = (i + 1) & m;
    }
}
static void tab_grow(tab_t *t);
static int tab_raise(tab_t *t, uint16_t lab, int16_t v) {      /* max-update; 1 if changed */
    if (4 * (t->n + 1) > 3 * t->cap) tab_grow(t);
    uint32_t m = t->cap - 1, i = hsh(lab) & m;
    for (;;) {
        if (t->val[i] == NEG) { t->lab[i] = lab; t->val[i] = v; t->n++; total_entries++; return 1; }
        if (t->lab[i] == lab) { if (v > t->val[i]) { t->val[i] = v; return 1; } return 0; }
        i = (i + 1) & m;
    }
}
static void tab_grow(tab_t *t) {
    tab_t o = *t;
    t->cap = o.cap ? 2 * o.cap : 8;
    t->n = 0;
    t->lab = malloc(t->cap * sizeof(uint16_t));
    t->val = malloc(t->cap * sizeof(int16_t));
    for (uint32_t i = 0; i < t->cap; i++) t->val[i] = NEG;
    total_entries -= o.n;
    for (uint32_t i = 0; i < o.cap; i++) if (o.val[i] != NEG) tab_raise(t, o.lab[i], o.val[i]);
    free(o.lab); free(o.val);
}


typedef struct { uint16_t lab; int16_t v; } upd_t;
static upd_t *ubuf;
static size_t ucap, un;
static int ty[16], opt[16][2], nopt[16], midv;
static void push(int lab, int v) {
    if (un == ucap) { ucap = ucap ? 2 * ucap : 1 << 16; ubuf = realloc(ubuf, ucap * sizeof(upd_t)); }
    ubuf[un].lab = (uint16_t)lab; ubuf[un].v = (int16_t)(v > 20000 ? 20000 : v); un++;
}
static void enum_down(int q, int lab_r, int w) {
    if (q == QW) { push(lab_r, w); return; }
    int m = (midv >> q) & 1;
    for (int i = 0; i < nopt[q]; i++) {
        int dn = opt[q][i];
        enum_down(q + 1, lab_r | (m << (2 * q)) | (dn << (2 * q + 1)), w - (m != dn));
    }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: hb_strip2 w k [MAXPASS [SCALE]]\n"); return 1; }
    QW = atoi(argv[1]); QK = atoi(argv[2]);
    P = QW + 2 * QK + 2; Q0 = QK + 1;
    int maxpass = argc > 3 ? atoi(argv[3]) : 2000;
    if (argc > 4) SCALE = atoi(argv[4]);
    PRUNE = (SCALE == 2);
    if (getenv("HB_THREADS")) NT = atoi(getenv("HB_THREADS"));
    if (NT < 1) NT = 1;
    if (NT > 256) NT = 256;
    if (QW < 1 || QW > 8 || P > 7) { fprintf(stderr, "need 1 <= w <= 8 and w + 2k + 2 <= 7\n"); return 1; }
    build_adm();
    build_next();
    size_t nkeys = (size_t)1 << (4 * P);
    alive = malloc(nkeys); Lm = calloc(nkeys, 1); Rm = calloc(nkeys, 1);
    pref_cnt = calloc(4096, sizeof(size_t)); pref_off = calloc(4096, sizeof(size_t));
    memset(alive, 1, nkeys);
    size_t n_all = gen_all(M_COUNT_ALL), kept = n_all;
    fprintf(stderr, "strip w = %d, k = %d (%d columns): %zu windows\n", QW, QK, P, n_all);
    for (int round = 1;; round++) {
        memset(Lm, 0, nkeys); memset(Rm, 0, nkeys); memset(pref_cnt, 0, 4096 * sizeof(size_t));
        size_t k = gen_all(M_MARK), na = 0;
        int same = 1;
        for (size_t i = 0; i < nkeys; i++) {
            uint8_t v = Lm[i] & Rm[i];
            if (v != alive[i]) same = 0;
            alive[i] = v; na += v;
        }
        fprintf(stderr, "  trim round %d: %zu windows kept, %zu keys alive\n", round, k, na);
        kept = k;
        if (same) break;
    }
    nwords = kept;
    words = malloc(nwords * sizeof(uint64_t) + 8);
    size_t off = 0;
    for (int p = 0; p < 4096; p++) { pref_off[p] = off; off += pref_cnt[p]; }
    gen_all(M_STORE);
    free(Lm); free(Rm);
    int32_t *kidx = malloc(nkeys * sizeof(int32_t));
    int32_t nk = 0;
    for (size_t k = 0; k < nkeys; k++) kidx[k] = alive[k] ? nk++ : -1;
    free(alive);
    tabs = calloc((size_t)nk, sizeof(tab_t));
    for (int32_t i = 0; i < nk; i++) tab_raise(&tabs[i], 0, 0);
    fprintf(stderr, "strip w = %d, k = %d: %zu windows, %zu on bi-infinite walks, %d keys, %d labels per key\n",
            QW, QK, n_all, nwords, nk, 1 << (2 * QW));
    int pass, changed = 0, diverged = 0;
    for (pass = 1; pass <= maxpass; pass++) {
        changed = 0;
        long long nup = 0;
        for (size_t i = 0; i < nwords; i++) {
            uint64_t w = words[i];
            tab_t *src = &tabs[kidx[colkey(w, 0)]], *dst = &tabs[kidx[colkey(w, 1)]];
            for (int q = 0; q < QW; q++) {
                int r = rowof(w, Q0 + q), a = (r >> 1) & 1, b = (r >> 4) & 1;
                ty[q] = (a && b) ? 2 : (!a && !b) ? 1 : 0;
            }
            un = 0;
            for (uint32_t s = 0; s < src->cap; s++) {
                if (src->val[s] == NEG) continue;
                int lab_l = src->lab[s], v = src->val[s], up = 0, mid = 0;
                for (int q = 0; q < QW; q++) { up |= ((lab_l >> (2 * q)) & 1) << q; mid |= ((lab_l >> (2 * q + 1)) & 1) << q; }
                int ok = 1, w0 = 0;
                for (int q = 0; q < QW && ok; q++) {
                    int m = (mid >> q) & 1;
                    int lf = q > 0 ? (mid >> (q - 1)) & 1 : 0, rt = q < QW - 1 ? (mid >> (q + 1)) & 1 : 0;
                    nopt[q] = 0;
                    for (int dn = 0; dn < 2; dn++) {
                        int n = ((up >> q) & 1) + dn + lf + rt;
                        if (PRUNE) {
                            if (m) {
                                if (ty[q] == 1 && n < 4) continue;
                                if (ty[q] == 0 && n < 3) continue;
                                if (ty[q] == 2 && n < 2) continue;
                            } else {
                                if (ty[q] == 1 && n == 4) continue;
                                if (ty[q] == 0 && n >= 3) continue;
                                if (ty[q] == 2 && n >= 2) continue;
                            }
                        }
                        opt[q][nopt[q]++] = dn;
                    }
                    if (!nopt[q]) ok = 0;
                    if (m) w0 += ty[q] == 2 ? SCALE : ty[q] == 1 ? -SCALE : 0;
                }
                if (!ok) continue;
                for (int q = -1; q < QW; q++) {          /* horizontal cuts in the middle row */
                    int l = q >= 0 ? (mid >> q) & 1 : 0, r = q + 1 < QW ? (mid >> (q + 1)) & 1 : 0;
                    if (l != r) w0 -= 1;
                }
                midv = mid;
                enum_down(0, 0, v + w0);
            }
            for (size_t u = 0; u < un; u++) {
                if (ubuf[u].v >= 20000) diverged = 1;
                if (tab_raise(dst, ubuf[u].lab, ubuf[u].v)) changed = 1;
            }
            nup += (long long)un;
        }
        fprintf(stderr, "  pass %d: %lld relaxations, %zu reached (key, label) pairs%s\n", pass, nup, total_entries, changed ? "" : " (stable)");
        if (!changed || diverged) break;
    }
    int best = NEG;
    for (int32_t i = 0; i < nk; i++) { int v = tab_get(&tabs[i], 0); if (v > best) best = v; }
    int holds = !diverged && changed == 0 && best <= 0;
    printf("hb_strip2 w = %d, k = %d: %zu windows, %zu on bi-infinite walks, %d keys; passes %d%s; best empty-to-empty weight %d; "
           "%zu reached pairs; HB %s finite set in a strip of width %d (Life on %d more columns each side)\n", QW, QK, n_all, nwords, nk, pass,
           diverged ? " (diverged: a positive cycle)" : (changed ? " (not converged)" : ""), best, total_entries,
           holds ? "HOLDS for every" : "FAILS for some (or undecided)", QW, QK);
    fflush(stdout);
    return holds ? 0 : 2;
}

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

   usage: hb_strip w k [MAXPASS [SCALE]]   (SCALE 4: control with constant 1/4, pruning off) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int P, SCALE = 2, PRUNE = 1, QW, QK, Q0;   /* P = W columns; Q on columns Q0 .. Q0+QW-1 */
static uint8_t adm[1 << 18];
static uint64_t *words;
static size_t nwords, capwords;

static int life(int c, int n) { return n == 3 || (c && n == 2); }

static void build_adm(void) {
    for (int code = 0; code < (1 << 18); code++) {
        int a = (code >> 4) & 1, b = (code >> 13) & 1, na = 0, nb = 0;
        for (int k = 0; k < 9; k++) if (k != 4) { na += (code >> k) & 1; nb += (code >> (9 + k)) & 1; }
        adm[code] = (life(a, na) == b) && (life(b, nb) == a);
    }
}

/* window code at the middle column from rows r0 (above), r1 (centre), r2 (below) */
static int wcode(int r0, int r1, int r2) {
    int rows[3] = {r0, r1, r2}, code = 0;
    for (int dj = 0; dj < 3; dj++)
        for (int c = 0; c < 3; c++)
            for (int t = 0; t < 2; t++)
                if ((rows[dj] >> (c + 3 * t)) & 1) code |= 1 << (c + 3 * dj + 9 * t);
    return code;
}

static int rowsbuf[16];
static void dfs(int depth) {
    if (depth == P) {
        uint64_t w = 0;
        for (int j = 0; j < P; j++) w |= (uint64_t)rowsbuf[j] << (6 * j);
        if (nwords == capwords) { capwords = capwords ? 2 * capwords : 1 << 20; words = realloc(words, capwords * 8); }
        words[nwords++] = w;
        return;
    }
    for (int r = 0; r < 64; r++) {
        rowsbuf[depth] = r;
        /* the window centred at column depth-1 (columns 1 .. P-2 obey the rule) */
        if (depth >= 2 && !adm[wcode(rowsbuf[depth - 2], rowsbuf[depth - 1], r)]) continue;
        dfs(depth + 1);
    }
}

static inline int rowof(uint64_t w, int j) { return (int)((w >> (6 * j)) & 63); }
static uint32_t colkey(uint64_t w, int lo) {          /* two columns from lo: 4 bits per row */
    uint32_t k = 0;
    for (int j = 0; j < P; j++) {
        int r = rowof(w, j);
        k |= (uint32_t)(((r >> lo) & 3) | (((r >> (3 + lo)) & 3) << 2)) << (4 * j);
    }
    return k;
}

static int16_t *g;
static int32_t *kidx;
static int nlab;
#define NEG (-30000)

/* per-word data for the label enumeration */
static int ty[16];                    /* middle column: 2 stator, 1 dead, 0 rotor */
static int64_t relax_count;
static int changed, diverged;
static int16_t *gsrc_row, *gdst_row;

static void rec(int q, int mid, int lab_l, int lab_r, int w) {
    if (q == QW) {
        int16_t s = gsrc_row[lab_l];
        if (s == NEG) return;
        int c = s + w;
        relax_count++;
        if (c > gdst_row[lab_r]) {
            if (c > 20000) { diverged = 1; c = 20000; }
            gdst_row[lab_r] = (int16_t)c;
            changed = 1;
        }
        return;
    }
    int m = (mid >> q) & 1;
    int lf = q > 0 ? (mid >> (q - 1)) & 1 : 0, rt = q < QW - 1 ? (mid >> (q + 1)) & 1 : 0;
    for (int up = 0; up < 2; up++)
        for (int dn = 0; dn < 2; dn++) {
            int n = up + dn + lf + rt;
            if (!PRUNE) { }
            else if (m) {
                if (ty[q] == 1 && n < 4) continue;
                if (ty[q] == 0 && n < 3) continue;
                if (ty[q] == 2 && n < 2) continue;
            } else {
                if (ty[q] == 1 && n == 4) continue;
                if (ty[q] == 0 && n >= 3) continue;
                if (ty[q] == 2 && n >= 2) continue;
            }
            int dw = (m != dn) ? -1 : 0;
            rec(q + 1, mid, lab_l | (up << (2 * q)) | (m << (2 * q + 1)), lab_r | (m << (2 * q)) | (dn << (2 * q + 1)), w + dw);
        }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: hb_strip w k [MAXPASS [SCALE]]\n"); return 1; }
    QW = atoi(argv[1]); QK = atoi(argv[2]);
    P = QW + 2 * QK + 2; Q0 = QK + 1;
    int maxpass = argc > 3 ? atoi(argv[3]) : 2000;
    if (argc > 4) SCALE = atoi(argv[4]);
    PRUNE = (SCALE == 2);
    if (QW < 1 || P > 8) { fprintf(stderr, "need w >= 1 and w + 2k + 2 <= 8\n"); return 1; }
    build_adm();
    dfs(0);
    size_t n_all = nwords;
    /* trim to words on bi-infinite walks */
    size_t nkeys = (size_t)1 << (4 * P);
    uint8_t *L = calloc(nkeys, 1), *R = calloc(nkeys, 1);
    for (;;) {
        memset(L, 0, nkeys); memset(R, 0, nkeys);
        for (size_t i = 0; i < nwords; i++) { L[colkey(words[i], 0)] = 1; R[colkey(words[i], 1)] = 1; }
        size_t k = 0;
        for (size_t i = 0; i < nwords; i++) {
            uint32_t a = colkey(words[i], 0), b = colkey(words[i], 1);
            if (L[a] && R[a] && L[b] && R[b]) words[k++] = words[i];
        }
        if (k == nwords) break;
        nwords = k;
    }
    kidx = malloc(nkeys * sizeof(int32_t));
    int32_t nk = 0;
    for (size_t k = 0; k < nkeys; k++) kidx[k] = (L[k] && R[k]) ? nk++ : -1;
    nlab = 1 << (2 * QW);
    g = malloc((size_t)nk * nlab * sizeof(int16_t));
    for (size_t i = 0; i < (size_t)nk * nlab; i++) g[i] = NEG;
    for (int32_t i = 0; i < nk; i++) g[(size_t)i * nlab] = 0;
    fprintf(stderr, "strip w = %d, k = %d (%d columns): %zu windows, %zu on bi-infinite walks, %d keys, %d labels per key (%.1f GB)\n",
            QW, QK, P, n_all, nwords, nk, nlab, (double)nk * nlab * 2 / 1e9);
    int pass = 0;
    for (pass = 1; pass <= maxpass; pass++) {
        changed = 0;
        relax_count = 0;
        for (size_t i = 0; i < nwords; i++) {
            uint64_t w = words[i];
            int32_t kl = kidx[colkey(w, 0)], kr = kidx[colkey(w, 1)];
            gsrc_row = g + (size_t)kl * nlab;
            gdst_row = g + (size_t)kr * nlab;
            int base = 0;
            for (int q = 0; q < QW; q++) {
                int r = rowof(w, Q0 + q), a = (r >> 1) & 1, b = (r >> 4) & 1;
                ty[q] = (a && b) ? 2 : (!a && !b) ? 1 : 0;
            }
            for (int mid = 0; mid < (1 << QW); mid++) {
                int w0 = 0;
                for (int q = 0; q < QW; q++)
                    if ((mid >> q) & 1) w0 += ty[q] == 2 ? SCALE : ty[q] == 1 ? -SCALE : 0;
                for (int q = -1; q < QW; q++) {          /* horizontal edges q -- q+1, Q's neighbours outside are 0 */
                    int l = q >= 0 ? (mid >> q) & 1 : 0, r = q + 1 < QW ? (mid >> (q + 1)) & 1 : 0;
                    if (l != r) w0 -= 1;
                }
                (void)base;
                rec(0, mid, 0, 0, w0);
            }
        }
        fprintf(stderr, "  pass %d: %lld relaxations%s\n", pass, (long long)relax_count, changed ? "" : " (stable)");
        if (!changed || diverged) break;
    }
    int best = NEG;
    for (int32_t i = 0; i < nk; i++) if (g[(size_t)i * nlab] > best) best = g[(size_t)i * nlab];
    int holds = !diverged && changed == 0 && best <= 0;
    printf("hb_strip w = %d, k = %d: %zu windows, %zu on bi-infinite walks, %d keys; passes %d%s; best empty-to-empty weight %d; "
           "HB %s finite set in a strip of width %d (Life on %d more columns each side)\n", QW, QK, n_all, nwords, nk, pass,
           diverged ? " (diverged: a positive cycle)" : (changed ? " (not converged)" : ""), best,
           holds ? "HOLDS for every" : "FAILS for some (or undecided)", QW, QK);
    return holds ? 0 : 2;
}

/* HB, exactly, for every period-2 configuration of vertical period p (ROADMAP track B).

   C version of search/hb_vperiod.py, for larger p.  A configuration of vertical period p is a walk
   on two-column strips; an edge is a cyclic 3 x p word (p rows of 6 bits: column c of generation t
   at bit c + 3 t) whose cyclic row triples are admissible pair windows.  HB for all finite Q is
   equivalent to the cut condition for vertically periodic Q (averaging flows), i.e. to: no walk from
   an empty label to an empty label has positive weight, where labels are Q on the two columns of a
   state and the weight of an edge is 2 (#S - #D) in Q in the middle column minus the cut edges in
   the middle column (cyclically) and between the middle and the right column.  Labels are pruned at
   the middle column (a violator of largest value per period and fewest cells: dead cells of Q have
   all 4 orthogonal neighbours in Q, rotors >= 3, stators >= 2; cells outside Q fewer), valid for
   p >= 3.  The labelled graph is implicit: every Bellman-Ford pass regenerates the edges from the
   words; potentials are int16 per (column-pair key, label).

   usage: hb_vper P [MAXPASS [SCALE]]   (SCALE 4: control with constant 1/4, pruning off; must fail)
   prints: words, words on bi-infinite walks, keys, passes, best empty-to-empty weight, verdict. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int P, SCALE = 2, PRUNE = 1;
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
        /* cyclic closure: triples (P-2, P-1, 0) and (P-1, 0, 1) */
        if (!adm[wcode(rowsbuf[P - 2], rowsbuf[P - 1], rowsbuf[0])]) return;
        if (!adm[wcode(rowsbuf[P - 1], rowsbuf[0], rowsbuf[1])]) return;
        uint64_t w = 0;
        for (int j = 0; j < P; j++) w |= (uint64_t)rowsbuf[j] << (6 * j);
        if (nwords == capwords) { capwords = capwords ? 2 * capwords : 1 << 20; words = realloc(words, capwords * 8); }
        words[nwords++] = w;
        return;
    }
    for (int r = 0; r < 64; r++) {
        rowsbuf[depth] = r;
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

static void rec(int j, int mid, int lab_l, int lab_r, int w) {
    if (j == P) {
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
    int m = (mid >> j) & 1;
    int up = (mid >> ((j + P - 1) % P)) & 1, dn = (mid >> ((j + 1) % P)) & 1;
    for (int c0 = 0; c0 < 2; c0++)
        for (int c2 = 0; c2 < 2; c2++) {
            int n = c0 + c2 + up + dn;
            if (!PRUNE) { /* no pruning */ }
            else if (m) {
                if (ty[j] == 1 && n < 4) continue;
                if (ty[j] == 0 && n < 3) continue;
                if (ty[j] == 2 && n < 2) continue;
            } else {
                if (ty[j] == 1 && n == 4) continue;
                if (ty[j] == 0 && n >= 3) continue;
                if (ty[j] == 2 && n >= 2) continue;
            }
            int dw = (m != c2) ? -1 : 0;
            rec(j + 1, mid, lab_l | (c0 << (2 * j)) | (m << (2 * j + 1)), lab_r | (m << (2 * j)) | (c2 << (2 * j + 1)), w + dw);
        }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: hb_vper P [MAXPASS]\n"); return 1; }
    P = atoi(argv[1]);
    int maxpass = argc > 2 ? atoi(argv[2]) : 2000;
    if (argc > 3) SCALE = atoi(argv[3]);           /* 4: the false inequality with constant 1/4 (control) */
    PRUNE = (SCALE == 2);
    if (P < 3 || P > 8) { fprintf(stderr, "P must be 3..8\n"); return 1; }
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
    nlab = 1 << (2 * P);
    g = malloc((size_t)nk * nlab * sizeof(int16_t));
    for (size_t i = 0; i < (size_t)nk * nlab; i++) g[i] = NEG;
    for (int32_t i = 0; i < nk; i++) g[(size_t)i * nlab] = 0;
    fprintf(stderr, "p = %d: %zu cyclic words, %zu on bi-infinite walks, %d keys, %d labels per key (%.1f GB)\n",
            P, n_all, nwords, nk, nlab, (double)nk * nlab * 2 / 1e9);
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
            for (int j = 0; j < P; j++) {
                int r = rowof(w, j), a = (r >> 1) & 1, b = (r >> 4) & 1;
                ty[j] = (a && b) ? 2 : (!a && !b) ? 1 : 0;
            }
            for (int mid = 0; mid < (1 << P); mid++) {
                int w0 = 0;
                for (int j = 0; j < P; j++) {
                    if ((mid >> j) & 1) w0 += ty[j] == 2 ? SCALE : ty[j] == 1 ? -SCALE : 0;
                    if (((mid >> j) & 1) != ((mid >> ((j + 1) % P)) & 1)) w0 -= 1;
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
    printf("hb_vper p = %d: %zu cyclic words, %zu on bi-infinite walks, %d keys; passes %d%s; best empty-to-empty weight %d; "
           "HB %s configuration of vertical period %d\n", P, n_all, nwords, nk, pass,
           diverged ? " (diverged: a positive cycle)" : (changed ? " (not converged)" : ""), best,
           holds ? "HOLDS for every" : "FAILS for some (or undecided)", P);
    return holds ? 0 : 2;
}

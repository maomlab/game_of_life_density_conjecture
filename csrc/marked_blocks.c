/* The blocks of a marked certificate for its fast Lean check (GolDensity/StripBlocks.lean, StripRepeat.lean; 2026-12-31, ROADMAP I.3).
   A block: the vertices {a, b} whose upper states share kind and last three letters, and so do the lower ones, cut into tiles of TA x TB states.  The vertices are numbered block by block.
   The blocks stand in the order of the two older letters of both states, then of the newest ones: a letter takes all vertices of a block to vertices whose older letters are the block's
   newer ones, so its targets lie close together, in few chunks of the table of the vertices.
   The states must be numbered by class (search/marked_lean_export.py, BLOCKS=1).

   marked_blocks NAME order LETTERS
       input   the table (.ltab, .lkind, .linf, ...), NAME.vkey, NAME.vh, NAME.vfst of csrc/marked_lean.c with ROWS=1
       output  NAME.bkey, NAME.bh: the same in the new order, the start vertices also in front if there are 2^28 or more; NAME.bfst; NAME.bblk (uint64: the first vertex of every block, then the end);
               NAME.bmod (uint64: the first block of every module, about LETTERS letters each, then the end)
   marked_blocks NAME blocks LEANNAME OUTDIR FIRST LAST PER
       the modules StripLEANNAMEV<k>.lean, FIRST <= k < LAST, at most PER blocks a theorem (fewer if they are large: the kernel keeps all numbers of a theorem), and StripLEANNAMEV<k>.bin with their blocks (format: GolDensity/StripLoad.lean); every row is checked against the potentials on the way */
#define NO_MAIN
#include "marked_lean.c"
enum { TA = 64, TB = 60 };
static uint64_t *CK; static int32_t *CF;                           /* a state's class (older letters << 9 | newest << 3 | kind), the first state of the class */
typedef struct { uint64_t k; uint32_t t, i; } Item;
static int64_t N0, N1; static const uint64_t *VK;                  /* the vertices in order: N0 of them from number N1 on; the start vertices may stand in front once more */
 static const int64_t *VH; static size_t NV;
static void classes(void) {
    CK = malloc(8 * (size_t)K); CF = malloc(4 * (size_t)K); if (!CK || !CF) exit(2);
    for (int32_t k = 0; k < K; k++) { CK[k] = (uint64_t)(INF[k] >> 6) << 9 | (uint64_t)(INF[k] & 63) << 3 | KIND[k]; CF[k] = k && CK[k] == CK[k - 1] ? CF[k - 1] : k; }
    uint8_t *seen = calloc(1 << 21, 1); for (int32_t k = 0; k < K; k++) if (CF[k] == k) { if (CK[k] >> 21 || seen[CK[k]]) { fprintf(stderr, "the states are not numbered by class\n"); exit(2); } seen[CK[k]] = 1; } free(seen);
}
static inline Item item(uint64_t key) {
    const int32_t a = (int32_t)(key >> 25), b = (int32_t)(key & 0x1FFFFFF); const uint64_t x = CK[a], y = CK[b]; const uint32_t ra = a - CF[a], rb = b - CF[b];
    Item r; r.k = (x >> 9) << 52 | (y >> 9) << 40 | (x & 511) << 31 | (y & 511) << 22 | ra / TA; r.t = (rb / TB) << 12 | (ra % TA) << 6 | rb % TB; r.i = 0;
    if (ra / TA >> 22 || rb / TB >> 20) { fprintf(stderr, "a class is too large\n"); exit(2); } return r;
}
static inline int less(Item x, Item y) { return x.k != y.k ? x.k < y.k : x.t < y.t; }
static int icmp(const void *a, const void *b) { const Item *x = a, *y = b; return less(*x, *y) ? -1 : less(*y, *x); }
static void isort(Item *v, size_t n, Item *w, int depth) {          /* merge sort, the halves at the same time */
    if (depth == 0 || n < 4096) { qsort(v, n, sizeof *v, icmp); return; }
    const size_t h = n / 2;
#pragma omp task
    isort(v, h, w, depth - 1);
#pragma omp task
    isort(v + h, n - h, w + h, depth - 1);
#pragma omp taskwait
    size_t i = 0, j = h, k = 0; while (i < h && j < n) w[k++] = less(v[j], v[i]) ? v[j++] : v[i++]; memcpy(w + k, v + i, (h - i) * sizeof *v); k += h - i; memcpy(w + k, v + j, (n - j) * sizeof *v);
    memcpy(v, w, n * sizeof *v);
}
static int64_t where(uint64_t key) {                               /* the new number of a vertex */
    const Item x = item(key); int64_t lo = N1, n = N0; while (n > 1) { const int64_t h = n >> 1; if (!less(x, item(VK[lo + h]))) lo += h; n -= h; }
    if (VK[lo] != key) { fprintf(stderr, "missing vertex\n"); exit(2); } return lo;
}
static int letters_of(uint64_t key) { int n = 0; EACH(key, { (void)to; n += x >= 0; }); return n; }

static int order(const char *nm, double per) {
    size_t n; const uint64_t *V = map(nm, ".vkey", &n); const int64_t nv = n / 8; const int64_t *h = map(nm, ".vh", &n); const uint32_t *F = rd(nm, ".vfst", ((size_t)4 << 18) * 64);
    if ((int64_t)n != 8 * nv || nv >= UINT32_MAX - 1024) return 2; const double t0 = now();
    Item *v = malloc(nv * sizeof *v), *w = malloc(nv * sizeof *w); if (!v || !w) return 2;
#pragma omp parallel for
    for (int64_t i = 0; i < nv; i++) { v[i] = item(V[i]); v[i].i = (uint32_t)i; }
#pragma omp parallel
#pragma omp single
    isort(v, nv, w, 4);
    free(w);
    /* the start vertices once more in front, when their numbers would not fit 28 bits */
    const int front = nv >= 1LL << 28 || getenv("FRONT"); int64_t nf = 0; Item *f = NULL;
    if (front) {
        uint8_t *st = calloc(nv, 1); if (!st) return 2;
#pragma omp parallel for
        for (size_t i = 0; i < (size_t)64 << 18; i++) if (WM[i >> 12] >> (i >> 6 & 63) & 1) st[F[i]] = 1;
        for (int64_t i = 0; i < nv; i++) nf += st[v[i].i];
        f = malloc(nf * sizeof *f); if (!f) return 2; nf = 0; for (int64_t i = 0; i < nv; i++) if (st[v[i].i]) f[nf++] = v[i];
        free(st);
    }
    /* the blocks */
    size_t cap = 1 << 20, nb = 0; uint64_t *B = malloc(8 * cap); if (!B) return 2;
#define CUT(v, n, at) for (int64_t i = 0; i < (n); i++) if (!i || (v)[i].k != (v)[i - 1].k || (v)[i].t >> 12 != (v)[i - 1].t >> 12) { if (nb + 2100 > cap) { B = realloc(B, 8 * (cap *= 2)); if (!B) return 2; } B[nb++] = (at) + i; }
    CUT(f, nf, 0)
    CUT(v, nv, nf)
    const int64_t all = nf + nv; B[nb] = all;
    uint64_t *K2 = malloc(8 * all); int64_t *H2 = malloc(8 * all); uint32_t *I = malloc(4 * nv); if (!K2 || !H2 || !I) return 2;
#pragma omp parallel for
    for (int64_t i = 0; i < all; i++) { const uint32_t o = i < nf ? f[i].i : v[i - nf].i; K2[i] = V[o]; H2[i] = h[o]; }
#pragma omp parallel for
    for (int64_t i = 0; i < nv; i++) I[v[i].i] = (uint32_t)(nf + i);
    for (int64_t i = 0; i < nf; i++) I[f[i].i] = (uint32_t)i;
    uint32_t *F2 = calloc((size_t)64 << 18, 4); if (!F2) return 2; uint32_t top = 0; for (size_t i = 0; i < (size_t)64 << 18; i++) if (WM[i >> 12] >> (i >> 6 & 63) & 1) { F2[i] = I[F[i]]; if (F2[i] > top) top = F2[i]; }
    if (top >> 28) { fprintf(stderr, "a start vertex has a number above 2^28\n"); return 2; }
    /* the modules */
    uint32_t *L = malloc(4 * nb); if (!L) return 2; double rows = 0;
#pragma omp parallel for schedule(dynamic, 1024) reduction(+:rows)
    for (size_t b = 0; b < nb; b++) { L[b] = letters_of(K2[B[b]]); rows += (double)L[b] * (B[b + 1] - B[b]); }
    uint64_t *M = malloc(8 * (nb + 1)); size_t nm_ = 0; double s = 0; if (!M) return 2; for (size_t b = 0; b < nb; b++) { if (!b || s >= per) { M[nm_++] = b; s = 0; } s += (double)L[b] * (B[b + 1] - B[b]) + 40. * (B[b + 1] - B[b]) + 300; } M[nm_] = nb;
    wr(nm, ".bkey", K2, 8 * all); wr(nm, ".bh", H2, 8 * all); wr(nm, ".bfst", F2, ((size_t)4 << 18) * 64); wr(nm, ".bblk", B, 8 * (nb + 1)); wr(nm, ".bmod", M, 8 * (nm_ + 1));
    { const int64_t c[2] = {nv, nf}; wr(nm, ".bnum", c, 16); }
    printf("%lld vertices (%lld of them twice) in %zu blocks (%lld numbers), %.0f letters read, %zu modules (%.0fs)\n", (long long)nv, (long long)nf, nb, (long long)all, rows, nm_, now() - t0);
    return 0;
}

typedef struct { uint8_t *p; int64_t n, cap; } Nib;                 /* nibbles of a number, the lowest first */
static void put(Nib *x, uint64_t v, int digits) { if (x->n + digits + 16 > x->cap) { x->p = realloc(x->p, x->cap = 2 * x->cap + 64); if (!x->p) exit(2); } for (int i = 0; i < digits; i++) { x->p[x->n++] = v & 15; v >>= 4; } }
typedef struct { uint64_t *p; size_t n, cap; } Bin;              /* 64-bit numbers */
static void u64(Bin *o, uint64_t v) { if (o->n == o->cap) { o->p = realloc(o->p, 8 * (o->cap = 2 * o->cap + 1024)); if (!o->p) exit(2); } o->p[o->n++] = v; }
static void num(Bin *o, Nib *x) {
    while (x->n & 15) put(x, 0, 1);
    int64_t w = x->n / 16; uint64_t *v = (uint64_t *)x->p; for (int64_t i = 0; i < w; i++) { uint64_t y = 0; for (int k = 15; k >= 0; k--) y = y << 4 | x->p[16 * i + k]; v[i] = y; }      /* in place: 8 bytes from 16 */
    while (w && !v[w - 1]) w--;
    u64(o, 8 * w); for (int64_t i = 0; i < w; i++) u64(o, v[i]); x->n = 0;
}
static void small(Bin *o, uint64_t v) { if (v) { u64(o, 8); u64(o, v); } else u64(o, 0); }
static void name(Bin *o, const char *s) { const size_t n = strlen(s); u64(o, n); for (size_t i = 0; i < n; i += 8) { uint64_t v = 0; memcpy(&v, s + i, n - i < 8 ? n - i : 8); u64(o, v); } }
static int ucmp(const void *a, const void *b) { const uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b; return x < y ? -1 : x > y; }
typedef struct { int32_t x; uint32_t j; } Hit;                      /* a letter (or -1 - s) and a target, bit 31: turned round (after the chunks are known) */
static int hcmp(const void *a, const void *b) { const Hit *x = a, *y = b; return x->x != y->x ? (x->x < y->x ? -1 : 1) : x->j < y->j ? -1 : x->j > y->j; }

static double SUM[8];
enum { QMAX = 1500 }; static const double WMAX = 1.5e8;               /* a block with more targets, or with more bytes of numbers, is cut in two; so many bytes at most in a theorem of several blocks */
/* writes the block of the vertices lo .. hi - 1, in parts if it is too large; adds their number to *count, an estimate of the bytes of all numbers that the kernel makes to *weight */
static int block(Bin *f, const uint64_t *V, const int64_t *h, int64_t lo, int64_t hi, uint64_t *count, double *weight) {
    const int ns = (int)(hi - lo); int bad = 0; int32_t A[TA], B[TB]; int na = 0, nb = 0; const int32_t a0 = (int32_t)(V[lo] >> 25), b0 = (int32_t)(V[lo] & 0x1FFFFFF);
    uint8_t ia[TA] = {0}, ib[TB] = {0}; const int32_t fa = CF[a0] + (a0 - CF[a0]) / TA * TA, fb = CF[b0] + (b0 - CF[b0]) / TB * TB;
    for (int64_t i = lo; i < hi; i++) { ia[(V[i] >> 25) - fa] = 1; ib[(V[i] & 0x1FFFFFF) - fb] = 1; }
    for (int k = 0; k < TA; k++) if (ia[k]) { ia[k] = na; A[na++] = fa + k; }
    for (int k = 0; k < TB; k++) if (ib[k]) { ib[k] = nb; B[nb++] = fb + k; }
    const int ka = KIND[a0], kb = KIND[b0], SA = ka >= 2 ? 17 : 64, SB = kb >= 2 ? 17 : 64, S = nb > SA ? nb : SA;
    size_t cap = 4096, nh = 0; Hit *H_ = malloc(cap * sizeof *H_); int64_t *J = malloc(8 * cap); if (!H_ || !J) exit(2);
    for (int64_t i = lo; i < hi; i++) {
        const int32_t a = (int32_t)(V[i] >> 25), b = (int32_t)(V[i] & 0x1FFFFFF);
        EACH(V[i], { const int64_t j = where(to); if (h[j] + w > h[i]) bad = 1; if (nh == cap) { cap *= 2; H_ = realloc(H_, cap * sizeof *H_); J = realloc(J, 8 * cap); if (!H_ || !J) exit(2); }
            int32_t p, q; if (x >= 0) { p = TAB[64 * (size_t)a + TOP[x]]; q = TAB[64 * (size_t)b + BOT[x]]; } else if (x >= -2) { p = TAB[64 * (size_t)a + (ka == 3 ? 48 : x == -1 ? 51 : 60)]; q = b; } else { p = a; q = TAB[64 * (size_t)b + (kb == 3 ? 48 : x == -3 ? 51 : 60)]; }
            H_[nh].x = x; H_[nh].j = p > q; J[nh++] = j; });
    }
    /* the targets */
    uint32_t *c = malloc(4 * nh + 4); size_t nc = 0; for (size_t i = 0; i < nh; i++) c[i] = (uint32_t)J[i];
    qsort(c, nh, 4, ucmp); for (size_t i = 0; i < nh; i++) if (!i || c[i] != c[nc - 1]) c[nc++] = c[i];
    for (size_t i = 0; i < nh; i++) { const uint32_t key = (uint32_t)J[i], *q = bsearch(&key, c, nc, 4, ucmp); H_[i].j = H_[i].j << 19 | (uint32_t)(q - c); }
    qsort(H_, nh, sizeof *H_, hcmp);
    size_t m = 0; for (size_t i = 0; i < nh; i++) if (!i || H_[i].x != H_[m - 1].x || H_[i].j != H_[m - 1].j) H_[m++] = H_[i];
    const double lanes = 8. * na * S, w = m * (8 * lanes + 6. * nc) + 24. * nc * nc + 6000. * nc + ns * (2 * lanes + 6000);
    if (ns > 1 && (nc > QMAX || w > WMAX)) { free(H_); free(J); free(c); const int64_t mid = (lo + hi) / 2; bad |= block(f, V, h, lo, mid, count, weight); return bad | block(f, V, h, mid, hi, count, weight); }
    if (nc >= 1 << 19) { fprintf(stderr, "too many targets\n"); exit(2); }
    ++*count; *weight += w;
    Nib x = {0}; int mq = 0; for (size_t i = 0; i < m; i++) if (H_[i].x >= 0) mq |= 1 << (H_[i].x >> 6);
    small(f, ns); small(f, na); small(f, nb); small(f, S); small(f, SB);
    for (int k = 0; k < na; k++) put(&x, A[k], 6);
    num(f, &x); for (int k = 0; k < nb; k++) put(&x, B[k], 6);
    num(f, &x); for (int64_t i = lo; i < hi; i++) put(&x, (uint64_t)ia[(V[i] >> 25) - fa] * S + ib[(V[i] & 0x1FFFFFF) - fb], 4);
    put(&x, (uint64_t)na * S, 4); num(f, &x);
    for (int s = 0; s < 4; s++) { size_t p = 0, q; while (p < m && H_[p].x != -1 - s) p++; for (q = p; q < m && H_[q].x == -1 - s; q++); if (q - p > 4095) exit(3); put(&x, 0, 3); put(&x, q - p, 3); for (size_t i = p; i < q; i++) put(&x, H_[i].j, 5); num(f, &x); }
    small(f, mq); small(f, nc); for (size_t i = 0; i < nc; i++) put(&x, c[i], 8);
    num(f, &x);
    size_t s0 = 0; while (s0 < m && H_[s0].x < 0) s0++;
    int letters = 0, low[64] = {0}, parts = 0; for (size_t i = s0; i < m; i++) if (i == s0 || H_[i].x != H_[i - 1].x) { letters++; parts += !low[BOT[H_[i].x]]++; }
    u64(f, parts);
    for (int u = 0; u < 64; u++) if (low[u]) { small(f, u); u64(f, low[u]);
        for (size_t i = s0; i < m; ) { size_t q = i; while (q < m && H_[q].x == H_[i].x) q++;
            if (BOT[H_[i].x] == u) { if (q - i > 4095) { fprintf(stderr, "too many targets of a letter\n"); exit(2); } put(&x, H_[i].x, 3); put(&x, q - i, 3); for (size_t p = i; p < q; p++) put(&x, H_[p].j, 5); num(f, &x); }
            i = q; } }
#pragma omp critical
    { SUM[0]++; SUM[1] += ns; SUM[2] += (double)ns * letters; SUM[3] += m; SUM[4] += letters; SUM[5] += nc; SUM[6] += na + nb; SUM[7] += (double)na * S; }
    free(H_); free(J); free(c); free(x.p); return bad;
}
static int blocks(const char *nm, char **a) {
    size_t n; VK = map(nm, ".bkey", &n); NV = n / 8; VH = map(nm, ".bh", &n); { int64_t *f = rd(nm, ".bnum", 16); N0 = f[0]; N1 = f[1]; free(f); } const uint64_t *B = map(nm, ".bblk", &n), *M = map(nm, ".bmod", &n); const long nm_ = n / 8 - 1;
    const char *N = a[0]; const long first = atol(a[2]), last = atol(a[3]) < nm_ ? atol(a[3]) : nm_, per = atol(a[4]); int bad = 0; const double t0 = now();
#pragma omp parallel for schedule(dynamic, 1) reduction(|:bad)
    for (long k = first; k < last; k++) {
        char fn[4096]; snprintf(fn, sizeof fn, "%s/Strip%sV%ld.lean", a[1], N, k); FILE *f = fopen(fn, "wb"); if (!f) { fprintf(stderr, "cannot write %s\n", fn); exit(2); } setvbuf(f, NULL, _IOFBF, 1 << 20);
        int parts = 0; Bin o = {0}, d = {0}; uint64_t *at = malloc(8 * (M[k + 1] - M[k] + 1)); if (!at) exit(2); at[0] = B[M[k]];
        for (uint64_t b = M[k]; b < M[k + 1]; ) {
            uint64_t n = 0; double w = 0; o.n = 0; while (b < M[k + 1] && n < (uint64_t)per && w < WMAX) { bad |= block(&o, VK, VH, B[b], B[b + 1], &n, &w); b++; }
            char nm2[4096]; snprintf(nm2, sizeof nm2, "%s_B%ld_%d", N, k, parts); name(&d, nm2); u64(&d, n); for (size_t i = 0; i < o.n; i++) u64(&d, o.p[i]);
            at[++parts] = B[b];
        }
        snprintf(fn, sizeof fn, "%s/Strip%sV%ld.bin", a[1], N, k); FILE *g = fopen(fn, "wb"); if (!g || fwrite(d.p, 8, d.n, g) != d.n || fclose(g)) { fprintf(stderr, "cannot write %s\n", fn); exit(2); }
        uint64_t hash = 0xCBF29CE484222325ULL; for (size_t i = 0; i < d.n; i++) { hash = (hash ^ d.p[i]) * 0x100000001B3ULL; hash ^= hash >> 29; }       /* so that a build tool sees when the data change */
        fprintf(f, "import GolDensity.Strip%s\n\n/-! Blocks of `%s` (generated by `search/marked_lean_export.py`, do not edit); the data file has %zu bytes, hash %016llx. -/\n\nnamespace StripRegular\n\nset_option Elab.async false\n\nload_blocks \"Strip%sV%ld.bin\"\n\n",
            N, N, 8 * d.n, (unsigned long long)hash, N, k);
        /* without Elab.async: else every theorem waits in a thread of its own that keeps its memory to the end, 10 GB in place of 0.7 */
        for (int p = 0; p < parts; p++) {
            fprintf(f, "set_option maxHeartbeats 0 in\ntheorem %s_V%ld_%d : %s.bAll %sX %s_B%ld_%d %llu = true := by decide +kernel\n", N, k, p, N, N, N, k, p, (unsigned long long)at[p]);
            fprintf(f, "theorem %s_N%ld_%d : (%s_B%ld_%d.map MPack.Blk.ns).sum = %llu := by decide +kernel\n\n", N, k, p, N, k, p, (unsigned long long)(at[p + 1] - at[p]));
        }
        fprintf(f, "set_option maxRecDepth 100000 in\ntheorem %s_VupTo%ld (hx : ∀ a < 64, ∀ b < 64, %s.nx a b = MNum.spread (MNum.or8 (%s.wm a b))) (hst : ∀ k < %s.K, %s.fSt k = true)\n    (h : MPack.BUpTo %s %sX %llu) : MPack.BUpTo %s %sX %llu :=\n  ",
            N, k, N, N, N, N, N, N, (unsigned long long)at[0], N, N, (unsigned long long)at[parts]);
        for (int p = 0; p < parts; p++) fprintf(f, "MPack.bUpTo_add hx hst (");
        fputs("h", f); for (int p = parts; p--; ) fprintf(f, ") %s_N%ld_%d %s_V%ld_%d", N, k, parts - 1 - p, N, k, parts - 1 - p);
        free(o.p); free(d.p); free(at);
        fprintf(f, "\n\nend StripRegular\n"); if (fclose(f)) { fprintf(stderr, "cannot write %s\n", fn); exit(2); }
    }
    printf("%ld modules, %.0f blocks: %.1f sources a block, %.1f letters, %.1f rows a letter of a block, %.2f rows a target, %.1f different targets, %.1f states, %.0f lanes a block (%.0fs)\n", last - first, SUM[0], SUM[1] / SUM[0], SUM[4] / SUM[0], SUM[2] / SUM[4], SUM[2] / SUM[3], SUM[5] / SUM[0], SUM[6] / SUM[0], SUM[7] / SUM[0], now() - t0);
    if (bad) fprintf(stderr, "a row fails\n");
    return bad;
}
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: marked_blocks NAME order LETTERS | NAME blocks LEANNAME OUTDIR FIRST LAST PER\n"); return 2; }
    load(argv[1]); classes();
    if (!strcmp(argv[2], "order") && argc == 4) return order(argv[1], atof(argv[3]));
    if (!strcmp(argv[2], "blocks") && argc == 8) return blocks(argv[1], argv + 3);
    return 2;
}

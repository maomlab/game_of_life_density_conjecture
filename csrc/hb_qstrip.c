/* Q-local HB, exactly, for every finite set inside a vertical strip of width w (ROADMAP track B).

   Q-local HB (QLIFE=1 MARGIN=0 in search/hb_violator_sat.py): the period-2 rule is imposed only at the
   cells of Q, every other cell is free, and the claim is 2 (#S - #D)(Q) <= |dQ|.  Here Q lies in the
   w central columns of W = w + 2 columns (the two outer columns are free and only matter as
   neighbours).  A configuration is a walk over rows; a row has W bits of generation A, W of B, and w
   bits of Q.  A state is a pair of rows (r0, r1); since r0 only matters for the Life rule at the Q
   cells of r1, it is stored only on the columns next to Q(r1) (canonical form; its Q bits are
   dropped, their vertical edges having been counted).  A transition (r0, r1) -> (r1, r2) is allowed
   if the Q cells of r1 obey the rule in both directions, and has weight
       a * 2 (#S - #D)(Q in r1) - b * (cut edges in row r1 and between r1 and r2).
   Q-local HB holds in the strip iff no walk from an empty-Q state back to one has positive weight
   (a = b = 1).  The update is factored: for each r1, M(r2 restricted to the columns next to Q(r1)) =
   max over valid canonical r0 of V(r0, r1), then every r2 is reached in one sweep.  Jacobi passes,
   so after t passes V is the best weight of walks of at most t transitions (used by the
   brute-force cross-check, search/hb_qstrip_check.py).

   ROTOR=1: a flag in the state records whether Q contains a rotor; the best value over such Q is
   printed (0: a tight set containing a rotor exists; < 0 at the stable pass: none, at any length).
   usage: [ROTOR=1] hb_qstrip w [MAXPASS [a b]]     (w <= 4; a = 2, b = 1 is a control that must fail)
   output: per pass the best value on empty-Q states and the largest value anywhere; "HOLDS" when a
   pass changes nothing and the empty-Q states stay at 0. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

static int w, W, R, NT = 8, CA = 1, CB = 1, ROT = 0;
static uint32_t ABM;                     /* A and B bits of a row */
static int32_t *V, *V2;
static const int32_t NEG = INT32_MIN / 4;
static int changed;

static inline int life(int c, int n) { return n == 3 || (c && n == 2); }
static inline uint32_t qcols(uint32_t r) { return ((r >> (2 * W)) & ((1u << w) - 1)) << 1; }
static inline uint32_t dil(uint32_t qc) { return (qc | (qc << 1) | (qc >> 1)) & ((1u << W) - 1); }
static inline uint32_t abmask(uint32_t d) { return d | (d << W); }
/* state index: r1 * 2^(2W) + canonical r0 (A, B bits) */
static inline size_t sidx(uint32_t r0c, uint32_t r1) { return ((size_t)r1 << (2 * W)) | r0c; }
static size_t NS1;                       /* states per rotor flag */

static inline int valid(uint32_t r0, uint32_t r1, uint32_t r2, uint32_t qc) {
    for (int c = 1; c <= w; c++) {
        if (!((qc >> c) & 1)) continue;
        uint32_t m3 = 7u << (c - 1), m2 = 5u << (c - 1);
        int na = __builtin_popcount(r0 & m3) + __builtin_popcount(r1 & m2) + __builtin_popcount(r2 & m3);
        int nb = __builtin_popcount((r0 >> W) & m3) + __builtin_popcount((r1 >> W) & m2) +
                 __builtin_popcount((r2 >> W) & m3);
        int a = (r1 >> c) & 1, b = (r1 >> (W + c)) & 1;
        if (life(a, na) != b || life(b, nb) != a) return 0;
    }
    return 1;
}

static inline int rowweight(uint32_t r1, uint32_t qc1, uint32_t qc2) {
    uint32_t A = r1 & ((1u << W) - 1), B = (r1 >> W) & ((1u << W) - 1), full = (1u << W) - 1;
    int s = __builtin_popcount(A & B & qc1), d = __builtin_popcount(~A & ~B & full & qc1);
    int horiz = __builtin_popcount((qc1 ^ (qc1 >> 1)) & ((1u << (W - 1)) - 1));
    int vert = __builtin_popcount(qc1 ^ qc2);
    return CA * 2 * (s - d) - CB * (horiz + vert);
}

static inline void amax(int32_t *p, int32_t v) {
    int32_t cur = __atomic_load_n(p, __ATOMIC_RELAXED);
    while (v > cur && !__atomic_compare_exchange_n(p, &cur, v, 1, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {}
}

typedef struct { int tid; } arg_t;

static void *pass_thread(void *vp) {
    int tid = ((arg_t *)vp)->tid;
    uint32_t nrows = 1u << R;
    int32_t *M = malloc(sizeof(int32_t) << (2 * W));
    uint32_t *r0list = malloc(sizeof(uint32_t) << (2 * W));
    int32_t *r0val = malloc(sizeof(int32_t) << (2 * W));
    int loc_changed = 0;
    for (uint32_t rr = tid; rr < (nrows << ROT); rr += NT) {
        uint32_t r1 = rr & (nrows - 1), fl = rr >> R;
        int32_t *Vf = V + fl * NS1;
        uint32_t qc1 = qcols(r1), D = dil(qc1), DM = abmask(D);
        uint32_t rotq = ((r1 ^ (r1 >> W)) & qc1) ? 1u : 0u;   /* a rotor among the Q cells of r1 */
        size_t off2 = ROT ? (size_t)(fl | rotq) * NS1 : 0;
        int n0 = 0;
        uint32_t s = 0;
        do {                                     /* submasks of DM: canonical r0 */
            int32_t v = Vf[sidx(s, r1)];
            if (v > NEG) { r0list[n0] = s; r0val[n0] = v; n0++; }
            s = (s - DM) & DM;
        } while (s);
        if (!n0) continue;
        s = 0;
        do {                                     /* r2 restricted to DM */
            int32_t best = NEG;
            for (int k = 0; k < n0; k++)
                if (r0val[k] > best && valid(r0list[k], r1, s, qc1)) best = r0val[k];
            M[s] = best;
            s = (s - DM) & DM;
        } while (s);
        for (uint32_t r2 = 0; r2 < nrows; r2++) {
            int32_t m = M[r2 & DM];
            if (m == NEG) continue;
            uint32_t qc2 = qcols(r2), D2 = abmask(dil(qc2));
            int32_t val = m + rowweight(r1, qc1, qc2);
            size_t j = off2 + sidx(r1 & D2, r2);
            if (val > V2[j]) { amax(&V2[j], val); loc_changed = 1; }
        }
    }
    if (loc_changed) __atomic_store_n(&changed, 1, __ATOMIC_RELAXED);
    free(M); free(r0list); free(r0val);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: hb_qstrip w [MAXPASS [a b]]\n"); return 1; }
    w = atoi(argv[1]); W = w + 2; R = 2 * W + w; ABM = (1u << (2 * W)) - 1;
    int maxpass = argc > 2 ? atoi(argv[2]) : 1000;
    if (argc > 4) { CA = atoi(argv[3]); CB = atoi(argv[4]); }
    if (getenv("HB_THREADS")) NT = atoi(getenv("HB_THREADS"));
    ROT = getenv("ROTOR") && atoi(getenv("ROTOR"));
    NS1 = (size_t)1 << (R + 2 * W);
    size_t nst = NS1 << ROT;
    V = malloc(nst * sizeof(int32_t)); V2 = malloc(nst * sizeof(int32_t));
    if (!V || !V2) { fprintf(stderr, "out of memory (%zu states)\n", nst); return 1; }
    for (size_t i = 0; i < nst; i++) V[i] = NEG;
    for (uint32_t r1 = 0; r1 < (1u << R); r1++) if (!qcols(r1)) V[sidx(0, r1)] = 0;
    printf("hb_qstrip w = %d (a = %d, b = %d): %u rows, %zu state slots, %d threads\n", w, CA, CB, 1u << R, nst, NT);
    fflush(stdout);
    int verdict = 0;
    for (int pass = 1; pass <= maxpass; pass++) {
        memcpy(V2, V, nst * sizeof(int32_t));
        changed = 0;
        pthread_t th[64]; arg_t args[64];
        for (int t = 0; t < NT; t++) { args[t].tid = t; pthread_create(&th[t], NULL, pass_thread, &args[t]); }
        for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
        int32_t *tmp = V; V = V2; V2 = tmp;
        int32_t bestend = NEG, bestany = NEG;
        size_t reached = 0;
        int32_t bestrot = NEG;
        for (uint32_t r1 = 0; r1 < (1u << R); r1++) if (!qcols(r1)) {
            if (V[sidx(0, r1)] > bestend) bestend = V[sidx(0, r1)];
            if (ROT && V[NS1 + sidx(0, r1)] > bestend) bestend = V[NS1 + sidx(0, r1)];
            if (ROT && V[NS1 + sidx(0, r1)] > bestrot) bestrot = V[NS1 + sidx(0, r1)];
        }
        if (ROT) printf("  pass %d: best over sets Q containing a rotor %d\n", pass, bestrot);
        for (size_t i = 0; i < nst; i++) if (V[i] > NEG) { reached++; if (V[i] > bestany) bestany = V[i]; }
        printf("  pass %d: best on empty-Q states %d, largest value %d, %zu states reached%s\n", pass, bestend,
               bestany, reached, changed ? "" : " (stable)");
        fflush(stdout);
        if (bestend > 0) { verdict = 1; break; }
        if (!changed) { verdict = 2; break; }
    }
    if (verdict == 1) printf("hb_qstrip w = %d (a = %d, b = %d): VIOLATED (a walk from empty Q to empty Q has positive weight)\n", w, CA, CB);
    else if (verdict == 2) printf("hb_qstrip w = %d (a = %d, b = %d): HOLDS for every finite Q in the strip (Life only on Q)\n", w, CA, CB);
    else printf("hb_qstrip w = %d (a = %d, b = %d): undecided after %d passes\n", w, CA, CB, maxpass);
    return 0;
}

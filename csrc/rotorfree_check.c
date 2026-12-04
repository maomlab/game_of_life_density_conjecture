/* Check a candidate correction psi of the still-life flow rule on every locally consistent 21-cell
 * plus of a period-2 configuration (ROADMAP 0.5; search/hb_rotorfree_rule.py).
 *
 * The plus around the centre x = (0, 0): rows -1..1 x cols -2..2 and cols -1..1 of rows -2, 2.  Each
 * cell has a state s = a + 2 b (a, b: generations 0, 1).  Local consistency: the period-2 rule (Life
 * in both directions) holds at the five cells whose 3 x 3 neighbourhood lies in the plus, (0, 0),
 * (0, +-1), (+-1, 0).  For each consistent plus with a non-rotor centre, the node condition
 *     q(x) <= div phi1(x) + div psi(x),     q = +2 stator, -2 dead,
 * is checked, where phi1 (values -1, 0, 1 half-units) reads the stators of the 3 x 4 block of each
 * edge (table STILL, 2^12 entries) and psi reads the same block in both generations (a sorted list
 * of (code, value) with real values, code = sum_k s_k 4^k over the block cells in the order dr = -1..1, dc = -1..2;
 * vertical edges use the transposed block, as in search/hb_repair.py).  psi = 0 on codes not listed.
 *
 * input (stdin):  4096 integers (STILL), then n, then n lines "code value"
 * output: number of consistent pluses, of non-rotor centres, of violations; up to MAXOUT violating
 *         pluses as lines "V s(-2,-1) s(-2,0) ... " (21 states in plus order).
 * With ADM = 1 (default) every other plus cell must be admissible: some completion of its
 * neighbours outside the plus satisfies the rule in both directions (as for pair windows).
 * With SAMPLE = p > 0, a random fraction p of the non-rotor pluses whose need q - div phi1 exceeds
 * -4 (others cannot be broken by psi in [-1, 1]) is printed as "P need codeE phiE codeW phiW codeS
 * phiS codeN phiN" (constraint data for the LP of search/hb_rotorfree_rule.py).
 * usage: rotorfree_check [MAXOUT [ADM [SAMPLE]]] < input
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static int STILL[4096];
static uint64_t *pc; static double *pv; static long np_;

/* plus cells in a fixed order; index of (r, c) */
static int IDX[5][6];   /* r+2, c+2 ; -1 if not in plus */
static int S[21];

static int at(int r, int c) { return S[IDX[r + 2][c + 2]]; }

static int life(int alive, int n) { return n == 3 || (alive && n == 2); }

static int rule_ok(int r, int c) {
    for (int t = 0; t < 2; t++) {
        int n = 0;
        for (int dr = -1; dr <= 1; dr++)
            for (int dc = -1; dc <= 1; dc++)
                if (dr || dc) n += (at(r + dr, c + dc) >> t) & 1;
        int cur = (at(r, c) >> t) & 1, nxt = (at(r, c) >> (1 - t)) & 1;
        if (life(cur, n) != nxt) return 0;
    }
    return 1;
}

/* partial view: some completion of the neighbours outside the plus satisfies the rule both ways */
static int adm_ok(int r, int c) {
    int vis[2] = {0, 0}, hid = 0;
    for (int dr = -1; dr <= 1; dr++)
        for (int dc = -1; dc <= 1; dc++) {
            if (!dr && !dc) continue;
            int rr = r + dr, cc = c + dc;
            if (rr < -2 || rr > 2 || cc < -2 || cc > 3 || IDX[rr + 2][cc + 2] < 0) { hid++; continue; }
            for (int t = 0; t < 2; t++) vis[t] += (at(rr, cc) >> t) & 1;
        }
    for (int t = 0; t < 2; t++) {
        int cur = (at(r, c) >> t) & 1, nxt = (at(r, c) >> (1 - t)) & 1, ok = 0;
        for (int e = 0; e <= hid && !ok; e++) ok = life(cur, vis[t] + e) == nxt;
        if (!ok) return 0;
    }
    return 1;
}
static int ADM = 0;
static double SAMPLE = 0.0;
static uint64_t rng = 88172645463325252ULL;
static double urand(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return (rng >> 11) * (1.0 / 9007199254740992.0); }
static int all_adm(void) {
    if (!ADM) return 1;
    for (int r = -2; r <= 2; r++)
        for (int c = -2; c <= 2; c++)
            if (IDX[r + 2][c + 2] >= 0 && !((r == 0 && c >= -1 && c <= 1) || (c == 0 && (r == -1 || r == 1))))
                if (!adm_ok(r, c)) return 0;
    return 1;
}

static double psi_of(uint64_t code) {
    long lo = 0, hi = np_ - 1;
    while (lo <= hi) {
        long m = (lo + hi) / 2;
        if (pc[m] == code) return pv[m];
        if (pc[m] < code) lo = m + 1; else hi = m - 1;
    }
    return 0;
}

/* flow on the horizontal edge (r, c) -> (r, c+1), and on the vertical edge (r, c) -> (r+1, c) */
static uint64_t lastcode;
static void hflow(int r, int c, int *f1, double *f2) {
    int k = 0, still = 0; uint64_t code = 0, p4 = 1;
    for (int dr = -1; dr <= 1; dr++)
        for (int dc = -1; dc <= 2; dc++, k++) {
            int s = at(r + dr, c + dc);
            if (s == 3) still |= 1 << k;
            code += (uint64_t)s * p4; p4 *= 4;
        }
    *f1 = STILL[still]; *f2 = psi_of(code); lastcode = code;
}

static void vflow(int r, int c, int *f1, double *f2) {
    int k = 0, still = 0; uint64_t code = 0, p4 = 1;
    for (int dr = -1; dr <= 1; dr++)
        for (int dc = -1; dc <= 2; dc++, k++) {
            int s = at(r + dc, c + dr);
            if (s == 3) still |= 1 << k;
            code += (uint64_t)s * p4; p4 *= 4;
        }
    *f1 = STILL[still]; *f2 = psi_of(code); lastcode = code;
}

int main(int argc, char **argv) {
    int maxout = argc > 1 ? atoi(argv[1]) : 50;
    ADM = argc > 2 ? atoi(argv[2]) : 1;
    SAMPLE = argc > 3 ? atof(argv[3]) : 0.0;
    for (int i = 0; i < 4096; i++) if (scanf("%d", &STILL[i]) != 1) return 1;
    if (scanf("%ld", &np_) != 1) return 1;
    pc = malloc(sizeof(uint64_t) * (np_ + 1)); pv = malloc(sizeof(double) * (np_ + 1));
    for (long i = 0; i < np_; i++) {
        unsigned long long c; double v;
        if (scanf("%llu %lf", &c, &v) != 2) return 1;
        pc[i] = c; pv[i] = v;
    }
    for (long i = 1; i < np_; i++) if (pc[i] < pc[i - 1]) { fprintf(stderr, "psi codes not sorted\n"); return 1; }
    int n = 0;
    for (int r = -2; r <= 2; r++)
        for (int c = -2; c <= 3; c++) {
            int in = (r >= -1 && r <= 1 && c >= -2 && c <= 2) || ((r == -2 || r == 2) && c >= -1 && c <= 1);
            IDX[r + 2][c + 2] = in ? n++ : -1;
        }
    /* enumerate: columns -2..2 of rows -1..1 (3 cells each), checking the row-0 rules as soon as
     * possible, then the 3 cells of row -2 (rule at (-1,0)), then row 2 (rule at (1,0)). */
    long long cons = 0, nonrot = 0, viol = 0, out = 0;
    int cols[5][3];
    for (int c = 0; c < 5; c++) for (int r = 0; r < 3; r++) cols[c][r] = IDX[r + 1][c];
    int top[3] = {IDX[0][1], IDX[0][2], IDX[0][3]}, bot[3] = {IDX[4][1], IDX[4][2], IDX[4][3]};
    for (int c0 = 0; c0 < 64; c0++) {
        for (int r = 0; r < 3; r++) S[cols[0][r]] = (c0 >> (2 * r)) & 3;
        for (int c1 = 0; c1 < 64; c1++) {
            for (int r = 0; r < 3; r++) S[cols[1][r]] = (c1 >> (2 * r)) & 3;
            for (int c2 = 0; c2 < 64; c2++) {
                for (int r = 0; r < 3; r++) S[cols[2][r]] = (c2 >> (2 * r)) & 3;
                if (!rule_ok(0, -1)) continue;
                for (int c3 = 0; c3 < 64; c3++) {
                    for (int r = 0; r < 3; r++) S[cols[3][r]] = (c3 >> (2 * r)) & 3;
                    if (!rule_ok(0, 0)) continue;
                    for (int c4 = 0; c4 < 64; c4++) {
                        for (int r = 0; r < 3; r++) S[cols[4][r]] = (c4 >> (2 * r)) & 3;
                        if (!rule_ok(0, 1)) continue;
                        for (int t3 = 0; t3 < 64; t3++) {
                            for (int k = 0; k < 3; k++) S[top[k]] = (t3 >> (2 * k)) & 3;
                            if (!rule_ok(-1, 0)) continue;
                            for (int b3 = 0; b3 < 64; b3++) {
                                for (int k = 0; k < 3; k++) S[bot[k]] = (b3 >> (2 * k)) & 3;
                                if (!rule_ok(1, 0)) continue;
                                if (!all_adm()) continue;
                                cons++;
                                int s0 = at(0, 0);
                                if (s0 == 1 || s0 == 2) continue;          /* rotor centre: no condition */
                                nonrot++;
                                int q = s0 == 3 ? 2 : -2;
                                int e1, w1, so1, n1; double e2, w2, so2, n2;
                                uint64_t ce, cw, cs, cn;
                                hflow(0, 0, &e1, &e2); ce = lastcode; hflow(0, -1, &w1, &w2); cw = lastcode;
                                vflow(0, 0, &so1, &so2); cs = lastcode; vflow(-1, 0, &n1, &n2); cn = lastcode;
                                if (SAMPLE > 0 && (q - (e1 - w1 + so1 - n1) > -4) && urand() < SAMPLE)
                                    printf("P %d %llu %d %llu %d %llu %d %llu %d\n", q - (e1 - w1 + so1 - n1),
                                           (unsigned long long)ce, e1, (unsigned long long)cw, w1,
                                           (unsigned long long)cs, so1, (unsigned long long)cn, n1);
                                double div = (e1 + e2) - (w1 + w2) + (so1 + so2) - (n1 + n2);
                                if (div < q - 1e-9) {
                                    viol++;
                                    if (out < maxout) {
                                        out++;
                                        printf("V");
                                        for (int i = 0; i < 21; i++) printf(" %d", S[i]);
                                        printf("\n");
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    printf("consistent %lld nonrotor %lld violations %lld\n", cons, nonrot, viol);
    return 0;
}

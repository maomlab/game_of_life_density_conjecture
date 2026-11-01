"""How much of the period-2 LP excess hangs on a few oscillators?  Re-solve the period-2 average LP
on a cols x rows pair window with the mixed window patterns of the given period-2 orbits forbidden
(orbit ids as numbered by p2_coboundary.orbits(32, periods=(2,)); e.g. 212 is the oscillator on the
torus <(5,0),(2,5)>, 92 the one on <(5,0),(2,4)>).  Forbidding genuine patterns is not a relaxation
of the true problem; it measures how much of the excess the fake solutions draw from these
oscillators.  On 3x3, forbidding the 328 mixed patterns of orbits 212 and 92 gives exactly 1/2
(EXACT=1: exact rational certificate, exact_lp.py).
usage: [EXACT=1] python3 p2_forbid.py COLS ROWS IDS [IDS ...]   (IDS = comma-separated orbit ids; from search/)"""
import os
import sys
import numpy as np
import highspy
import scipy.sparse as sp
from p2avg_lp import setup
from certlib import admissible_patterns, keys
from p2_coboundary import orbits, unfold, life, offsets
k, l = int(sys.argv[1]), int(sys.argv[2])
W, cons, terms = setup(k, l)
pats = admissible_patterns(W, cons)
idx = {q: i for i, q in enumerate(W)}
val = 0.5 * (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(float)
syms = offsets(k, l); half = k * l
orbs = list(orbits(32, periods=(2,)))
def codes_of(oid):
    a, b, s, xx = orbs[oid]
    Z0 = unfold(a, b, s, xx, 48); Z1 = life(Z0)
    vy, vx = np.mgrid[0:b, 0:a]; vy = vy.ravel() + 8; vx = vx.ravel() + 8
    out = set()
    for Za, Zb in ((Z0, Z1), (Z1, Z0)):
        for off in syms:
            yy = vy[:, None] + off[None, :, 1]; xs = vx[:, None] + off[None, :, 0]
            P = np.concatenate([Za[yy, xs], Zb[yy, xs]], axis=1).astype(np.int64)
            out |= set((P << np.arange(2 * half, dtype=np.int64)).sum(axis=1).tolist())
    return out
def lp(keep):
    P = pats[keep]; v = val[keep]; N = len(P)
    offs, nv = [], 1
    for d, pts in terms: offs.append(nv); nv += 1 << len(pts)
    r = np.arange(N); rows = [r]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
    for (d, pts), o in zip(terms, offs):
        rows += [r, r]; cols += [o + keys(P, W, pts, d), o + keys(P, W, pts, (0, 0, 0))]; vals += [np.ones(N), -np.ones(N)]
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv)); A.sum_duplicates()
    h = highspy.Highs(); h.setOptionValue("output_flag", False); h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf; L = highspy.HighsLp(); L.num_col_ = nv; L.num_row_ = N
    c = np.zeros(nv); c[0] = 1; lo = np.full(nv, -30.0); hi = np.full(nv, 30.0); lo[0] = -inf; hi[0] = inf
    L.col_cost_ = c; L.col_lower_ = lo; L.col_upper_ = hi; L.row_lower_ = np.full(N, -inf); L.row_upper_ = -v
    L.a_matrix_.format_ = highspy.MatrixFormat.kColwise; L.a_matrix_.start_ = A.indptr.astype(np.int32)
    L.a_matrix_.index_ = A.indices.astype(np.int32); L.a_matrix_.value_ = A.data
    h.passModel(L); h.run(); return h.getSolution().col_value[0]
mask = (1 << half) - 1
static = (pats & mask) == (pats >> half)
print(f"{k}x{l}: all patterns {lp(np.ones(len(pats), bool)):.6f}")
for arg in sys.argv[3:]:
    ids = [int(t) for t in arg.split(',')]
    name = ", ".join(f"<({orbs[o][0]},0),({orbs[o][2]},{orbs[o][1]})>" for o in ids)
    forb = set().union(*[codes_of(o) for o in ids])
    keep = ~(np.isin(pats, np.array(sorted(forb), dtype=np.int64)) & ~static)
    value = lp(keep)
    print(f"  forbid mixed patterns of {name} ({(~keep).sum()} patterns): {value:.6f}", flush=True)
    if os.environ.get('EXACT') and abs(value - 0.5) < 1e-7:
        # exact rational certificate for 2 * density <= 1 on the remaining patterns
        from fractions import Fraction
        from exact_lp import exact_cert
        ok = exact_cert(W, cons, terms, Fraction(1), pats=pats[keep], val=(2 * val[keep]).astype(np.int64),
                        out=f"logs/p2_forbid_{k}{l}_{arg.replace(',', '_')}_exact.pkl")
        print(f"  exact certificate of value 1/2: {ok}", flush=True)

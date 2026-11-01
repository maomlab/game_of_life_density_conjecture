"""Period-2 certificate on two generations of a thin w x h block (GolDensity/SpaceTime.lean with
S = (0, 0, 2)), with rounded tables (the LP value is not a simple rational).

The thin windows (3 columns) are the most efficient period-2 windows we found (3 x 5: LP value
0.50926 with 1.0e7 admissible patterns, against 0.51039 for 4 x 4 with 1.0e7); in the limit of
infinite height they are exact (paper, sec:period2).  Transfers: e1 and e2 on the whole window, and
e3 on the origin cell with h(a) = a/2, so that P(0) + h(P(0 + e3)) - h(P(0)) is the average of the
two phases.  None of them wraps around, so the window order is kept.

Steps: start from the GPU solution of ext/pk_gpu.py (0 0 2 w h), polish it by an interior-point LP
in a trust region (with all entries within delta of the start, a row moves by at most 6 delta, so
rows more than 12 delta below the start maximum can never be binding), round every table entry to
the grid 1/DEN, and compute the exact maximum of the certificate inequality over all admissible
patterns in integers.  That maximum C over den = DEN is the certified value.
usage: [CVAL=c] python3 p2_export.py w h DEN OUTDIR R FILES     (run from search/)"""
import os
import sys
import time
import pickle
from fractions import Fraction as F
import numpy as np
import certlib
from certlib import keys, build_tree, factor_table
from st_twist import st_window, rep
from st_export import lp_solve, emit, write_modules
from pk_export import values
sys.path.insert(0, "ext")
from pk_gpu import admissible_chunked


def p2_window(w, h):
    S = (0, 0, 2)
    W, cons, terms = st_window(S, w, h)
    W = sorted(W)                                      # (i, j, t) lexicographic
    terms = [(d, sorted(pts)) for d, pts in terms if d != (0, 0, 1)]
    terms.append(((0, 0, 1), [(0, 0, 0)]))
    return S, W, cons, terms


def main():
    w, h, DEN = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    outdir, R, FILES = sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
    assert DEN % 2 == 0
    S, W, cons, terms = p2_window(w, h)
    certlib.NORM = lambda q: rep(q, S)
    name, mod = f"certP2T{w}{h}", f"CertP2T{w}{h}"
    t0 = time.time()
    cache = f"logs/p2_{w}{h}_pats.npy"
    if os.path.exists(cache):
        pats = np.load(cache)
    else:
        pats = admissible_chunked(W, cons)
        np.save(cache, pats)
    idx = {q: n for n, q in enumerate(W)}
    live = ((pats >> idx[(0, 0, 0)]) & 1).astype(np.int64)
    print(f"{name}: |W|={len(W)} cons={len(cons)} patterns={len(pats)} ({time.time() - t0:.0f}s)",
          flush=True)
    # GPU start (ext/pk_gpu.py layout: points in st_window order, time-averaged objective)
    _, _, terms0 = st_window(S, w, h)
    terms0 = [(d, pts) for d, pts in terms0 if d != (0, 0, 1)]
    xs = np.load(f"ext/pk_0_0_2_{w}{h}.npy")
    parts, o0 = [], 0
    for (d, pts), (d0, pts0) in zip(terms[:-1], terms0):
        assert d == d0 and sorted(pts0) == pts
        n = len(pts)
        old = xs[o0:o0 + (1 << n)]; o0 += 1 << n
        kk = np.arange(1 << n)
        kold = np.zeros(1 << n, dtype=np.int64)
        for m, q in enumerate(pts):
            kold |= ((kk >> m) & 1) << pts0.index(q)
        parts.append(old[kold])
    parts.append(np.array([0.0, 0.5]))                # h(a) = a / 2 on the origin
    xg = np.concatenate(parts)
    offs_g = np.cumsum([1] + [1 << len(pts) for d, pts in terms])[:-1]
    vg = values(pats, W, terms, np.concatenate([[0.0], xg]), offs_g, live)
    ub = vg.max()
    print(f"  GPU start: max {ub:.6f} ({time.time() - t0:.0f}s)", flush=True)
    delta = float(os.environ.get("DELTA", "0.002"))
    rows = np.nonzero(vg > ub - 12 * delta)[0]
    x, offs = lp_solve(W, cons, terms, pats[rows], live[rows], (xg - delta, xg + delta))
    v = values(pats, W, terms, x, offs, live)
    print(f"  trust region {delta}: rows {len(rows)} LP {x[0]:.7f}, full max {v.max():.7f} "
          f"({time.time() - t0:.0f}s)", flush=True)
    # round to the grid 1/DEN and take the exact integer maximum
    trees, dense = [], []
    for (dd, pts), o in zip(terms, offs):
        used = np.union1d(keys(pats, W, pts, dd), keys(pats, W, pts, (0, 0, 0)))
        full = [None] * (1 << len(pts))
        tab = np.round(x[o:o + (1 << len(pts))] * DEN).astype(np.int64)
        for kk in used.tolist():
            full[kk] = int(tab[kk])
        tr = build_tree(full)
        trees.append(tr)
        dense.append(np.array(factor_table(pts, tr), dtype=np.int64))
    tot = DEN * live
    for (dd, pts), tb in zip(terms, dense):
        tot = tot + tb[keys(pats, W, pts, dd)] - tb[keys(pats, W, pts, (0, 0, 0))]
    C = int(tot.max())
    print(f"  rounded to 1/{DEN}: exact max {C}/{DEN} = {C / DEN:.7f} ({time.time() - t0:.0f}s)",
          flush=True)
    # optional slack for the branch-and-bound checker: certify the value CVAL/DEN >= the maximum
    C = max(C, int(os.environ.get("CVAL", "0")))
    print(f"  certified value {C}/{DEN}; tight patterns {(tot == C).sum()}, "
          f"within 1e-4: {(tot >= C - DEN // 10000).sum()}", flush=True)
    pickle.dump({"C": C, "D": DEN, "x": x, "offs": offs}, open(f"logs/{name}.pkl", "wb"))
    if outdir == "-":
        return
    doc = f"Period-2 certificate on two generations of a {w} x {h} block; value {C}/{DEN}."
    src = emit(name, W, cons, terms, trees, C, DEN, S, doc)
    comb = write_modules(outdir, name, mod, len(W), src, R, FILES)
    open(os.path.join(outdir, f"{mod}Combine.txt"), "w").write(comb)
    print(f"wrote {mod}: {len(src)} bytes, R={R}, files={FILES}, c/den={C}/{DEN}")


if __name__ == "__main__":
    main()

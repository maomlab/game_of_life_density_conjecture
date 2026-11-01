"""Certificate for oscillators of period dividing k (roadmap E8; GolDensity/SpaceTime.lean with
S = (0, 0, k)).  The window is k layers of a 3 x 3 block; a Life constraint in layer k - 1 has its
target in layer 0.  Transfers: e1 and e2 on the whole window, and e3 on the origin column
{(0,0,0), (0,0,1)} (with h(a, b) = (2a + b)/3 it turns the objective P(0) into the time average
of the origin column, the formulation of ext/pk_gpu.py).  None of them wraps around, so the
window order (i, j, t) is kept by every transfer.

The LP has ~8.5 10^6 admissible patterns for k = 3.  It is solved by row generation: start from
the rows that are nearly tight for the GPU solution (ext/pk_gpu.py), solve with HiGHS, add the
most violated rows of the full pattern set, and repeat.  The optimum 1/2 is then reconstructed
exactly on the final row set (exact_lp.py) and checked exactly on every admissible pattern.
usage: python3 pk_export.py k ../GolDensity/Certs [R FILES]"""
import math
import os
import sys
import time
import pickle
from fractions import Fraction as F
import numpy as np
import certlib
from certlib import keys, build_tree, factor_table
from exact_lp import exact_cert
from st_twist import st_window, rep
from st_export import lp_solve, emit, write_modules
sys.path.insert(0, "ext")
from pk_gpu import admissible_chunked


def pk_window(k):
    S = (0, 0, k)
    W, cons, terms = st_window(S, 3, 3)
    W = sorted(W)                                      # (i, j, t) lexicographic
    terms = [(d, sorted(pts)) for d, pts in terms if d != (0, 0, 1)]
    terms.append(((0, 0, 1), [(0, 0, 0), (0, 0, 1)]))
    return S, W, cons, terms


def values(pats, W, terms, x, offs, val):
    v = val.astype(np.float64).copy()
    for (d, pts), o in zip(terms, offs):
        v += x[o + keys(pats, W, pts, d)] - x[o + keys(pats, W, pts, (0, 0, 0))]
    return v


def main():
    k, outdir = int(sys.argv[1]), sys.argv[2]
    R = int(sys.argv[3]) if len(sys.argv) > 3 else 9
    FILES = int(sys.argv[4]) if len(sys.argv) > 4 else 16
    S, W, cons, terms = pk_window(k)
    certlib.NORM = lambda q: rep(q, S)
    name, mod = f"certP{k}", f"CertP{k}"
    t0 = time.time()
    pats = admissible_chunked(W, cons)
    idx = {q: n for n, q in enumerate(W)}
    live = ((pats >> idx[(0, 0, 0)]) & 1).astype(np.int64)
    print(f"{name}: |W|={len(W)} cons={len(cons)} patterns={len(pats)} ({time.time() - t0:.0f}s)",
          flush=True)
    # Start from the GPU solution of ext/pk_gpu.py (time-averaged objective, transfers e1, e2, points in
    # st_window order), mapped to this layout: table bits permuted to the sorted points, and the
    # fixed time table h(a, b) = (2a + b)/3 that turns P(0) into the time average
    _, _, terms0 = st_window(S, 3, 3)
    terms0 = [(d, pts) for d, pts in terms0 if d != (0, 0, 1)]
    xs = np.load(f"ext/pk_0_0_{k}_33.npy")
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
    parts.append(np.array([0.0, 2 / 3, 1 / 3, 1.0]))
    xg = np.concatenate(parts)
    offs_g = np.cumsum([1] + [1 << len(pts) for d, pts in terms])[:-1]
    vg = values(pats, W, terms, np.concatenate([[0.0], xg]), offs_g, live)
    ub = vg.max()
    print(f"  GPU: max {ub:.6f} ({time.time() - t0:.0f}s)", flush=True)
    # Trust region around it: with every table entry within delta of the GPU values, a row
    # changes by at most 6 delta (each row reads 6 entries), so rows with GPU value below
    # 1/2 - 6 delta stay below 1/2 and can be left out.
    delta = 0.005
    while True:
        rows = np.nonzero(vg > 0.5 - 6 * delta - 1e-6)[0]
        bounds = (xg - delta, xg + delta)
        x, offs = lp_solve(W, cons, terms, pats[rows], live[rows], bounds)
        print(f"  trust region {delta}: rows {len(rows)} LP {x[0]:.9f} ({time.time() - t0:.0f}s)",
              flush=True)
        if x[0] < 0.5 + 1e-7:
            break
        delta *= 2
        assert delta < 0.5, "no trust region reaches 1/2"
    v = values(pats, W, terms, x, offs, live)
    print(f"  full max {v.max():.9f}", flush=True)
    # exact reconstruction on the final rows, then an exact check on all patterns
    cstar = F(1, 2)
    for attempt in range(5):
        pkl = f"logs/{name}.pkl"
        ok = exact_cert(W, cons, terms, cstar, tol=1e-6, DEN=10 ** 6, out=pkl, pats=pats[rows],
                        val=live[rows], bounds=bounds)
        assert ok, "exact reconstruction failed"
        d = pickle.load(open(pkl, "rb"))
        hx, Lden, offs = d["h"], d["L"], d["offs"]
        D = Lden * 2 // math.gcd(Lden, 2)
        C = int(cstar * D)
        trees, dense = [], []
        for (dd, pts), o in zip(terms, offs):
            used = set(keys(pats, W, pts, dd).tolist()) | set(keys(pats, W, pts, (0, 0, 0)).tolist())
            full = [None] * (1 << len(pts))
            for kk in used:
                v_ = hx[o + kk - 1] * D
                assert v_.denominator == 1
                full[kk] = int(v_)
            tr = build_tree(full)
            trees.append(tr)
            dense.append(np.array(factor_table(pts, tr), dtype=object if D > 10 ** 14 else np.int64))
        tot = D * live.astype(object if D > 10 ** 14 else np.int64)
        for (dd, pts), tb in zip(terms, dense):
            tot = tot + tb[keys(pats, W, pts, dd)] - tb[keys(pats, W, pts, (0, 0, 0))]
        bad = np.nonzero(tot > C)[0]
        print(f"exact check on all {len(pats)} patterns (D = {D}): max {tot.max()} <= C {C}: "
              f"{len(bad) == 0} ({time.time() - t0:.0f}s)", flush=True)
        if len(bad) == 0:
            break
        rows = np.union1d(rows, bad)
    assert len(bad) == 0
    doc = f"Period-{k} certificate: life^[{k}] x = x; value {F(C, D)}."
    src = emit(name, W, cons, terms, trees, C, D, S, doc)
    n = len(W)
    comb = write_modules(outdir, name, mod, n, src, R, FILES)
    open(os.path.join(outdir, f"{mod}Combine.txt"), "w").write(comb)
    print(f"wrote {mod}: {len(src)} bytes, R={R}, files={FILES}, c/den={F(C, D)}")


if __name__ == "__main__":
    main()

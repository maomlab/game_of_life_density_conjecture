"""Period-k certificate with small tables (roadmap E8), for a kernel check that fits in memory.

As pk_export.py, but the transfers e1 and e2 are split by time: for each t there is a term with
the 12-cell slice of the 3 x 3 block (minus a column for e1, a row for e2) in the generations t and
t+1 (mod k).  With all k tables equal this is the time-structured form of pk_smooth.py, whose
solution (logs/pk_smooth_{k}.npy) starts the trust region; the exact LP lets the k tables differ.
Each row reads 4k + 2 table entries, so with every entry within delta of the start a row moves by
at most (4k + 2) delta.  The trees have at most 4096 leaves, instead of 2^18 in pk_export.py,
and the window is ordered generation by generation, so that the branch-and-bound checker sees
every Life constraint completed as soon as the next generation is assigned.
usage: python3 pk_export_struct.py k ../GolDensity/Certs [R FILES]"""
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
from pk_export import values
from pk_maxplus import C1, C2
sys.path.insert(0, "ext")
from pk_gpu import admissible_chunked


def window_struct(k):
    S = (0, 0, k)
    W, cons, _ = st_window(S, 3, 3)
    order = lambda q: (q[2], q[0], q[1])        # generation first: constraints complete early
    W = sorted(W, key=order)
    terms, src = [], []
    for d, cells in (((1, 0, 0), C1), ((0, 1, 0), C2)):
        for t in range(k):
            layers = (t, (t + 1) % k)
            pts = sorted(((i, j, tt) for tt in layers for (i, j) in cells), key=order)
            # position of each point in the bit order of pk_smooth.slice_key
            old = [layers.index(q[2]) * len(cells) + cells.index((q[0], q[1])) for q in pts]
            terms.append((d, pts))
            src.append((0 if d == (1, 0, 0) else 1, old))
    terms.append(((0, 0, 1), [(0, 0, 0), (0, 0, 1)]))
    return S, W, cons, terms, src


def main():
    k, outdir = int(sys.argv[1]), sys.argv[2]
    R = int(sys.argv[3]) if len(sys.argv) > 3 else 9
    FILES = int(sys.argv[4]) if len(sys.argv) > 4 else 16
    S, W, cons, terms, src = window_struct(k)
    certlib.NORM = lambda q: rep(q, S)
    name, mod = f"certP{k}", f"CertP{k}"
    t0 = time.time()
    pats = admissible_chunked(W, cons)
    idx = {q: n for n, q in enumerate(W)}
    live = ((pats >> idx[(0, 0, 0)]) & 1).astype(np.int64)
    print(f"{name} (small tables): |W|={len(W)} terms={len(terms)} patterns={len(pats)} "
          f"({time.time() - t0:.0f}s)", flush=True)
    g = np.load(f"logs/pk_smooth_{k}.npy")
    parts = []
    for (m, old), (d, pts) in zip(src, terms[:-1]):
        kk = np.arange(1 << len(pts))
        kold = np.zeros(len(kk), dtype=np.int64)
        for pos, o in enumerate(old):
            kold |= ((kk >> pos) & 1) << o
        parts.append(g[m * 4096:(m + 1) * 4096][kold])
    parts.append(np.array([0.0, 2 / 3, 1 / 3, 1.0]))
    xg = np.concatenate(parts)
    offs_g = np.cumsum([1] + [1 << len(pts) for d, pts in terms])[:-1]
    vg = values(pats, W, terms, np.concatenate([[0.0], xg]), offs_g, live)
    print(f"  start: max {vg.max():.6f} ({time.time() - t0:.0f}s)", flush=True)
    width = 4 * k + 2
    delta = 0.002
    while True:
        rows = np.nonzero(vg > 0.5 - width * delta - 1e-6)[0]
        bounds = (xg - delta, xg + delta)
        x, offs = lp_solve(W, cons, terms, pats[rows], live[rows], bounds)
        print(f"  trust region {delta}: rows {len(rows)} LP {x[0]:.9f} ({time.time() - t0:.0f}s)",
              flush=True)
        if x[0] < 0.5 + 1e-7:
            break
        delta *= 2
        assert delta < 0.2, "no trust region reaches 1/2"
    cstar = F(1, 2)
    for attempt in range(5):
        pkl = f"logs/{name}_small.pkl"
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
    doc = f"Period-{k} certificate (small tables): life^[{k}] x = x; value {F(C, D)}."
    srcl = emit(name, W, cons, terms, trees, C, D, S, doc)
    comb = write_modules(outdir, name, mod, len(W), srcl, R, FILES)
    open(os.path.join(outdir, f"{mod}Combine.txt"), "w").write(comb)
    print(f"wrote {mod}: {len(srcl)} bytes, R={R}, files={FILES}, c/den={F(C, D)}")


if __name__ == "__main__":
    main()

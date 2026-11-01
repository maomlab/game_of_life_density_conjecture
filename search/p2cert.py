"""Period-2 certificates on thin pair windows whose two phases have different shapes
(GolDensity/SpaceTime.lean with S = (0, 0, 2)): phase 0 on a w0 x h0 block, phase 1 on a w1 x h1
block, both centred, with the Life constraints of phase 1 wrapping around to phase 0.

  gpu     solve the LP (time-averaged objective, transfers e1, e2) by the entropy-smoothed dual on
          the GPU; save the full tables to logs/p2c_{shape}_gpu.npy
  export  polish in a trust region (interior point), round the tables to 1/DEN, compress them
          (below), check the certificate inequality exactly in integers on every admissible
          pattern, and write the Lean data and prefix modules (CertP2C{shape}*)

Transfers: e1, e2 on every point whose translate stays in the window, and e3 on the origin cell with
h(a) = a/2, so that P(0) + h(P(0 + e3)) - h(P(0)) is the average of the two phases.  No transfer
wraps around, so the window order (i, j, t) is kept and the plain SCert checker applies.

Compression.  A table is stored as a decision tree that splits on its points in order; a node
collapses to a leaf when all used entries below it are equal.  Every row (admissible pattern) reads
each table at most twice, once with + (the translated points) and once with -.  Setting all entries
of a node to one value v changes a row by (v - old) on the + side and -(v - old) on the - side, so
with half of each row's slack reserved for each side, the feasible v form an interval, and all nodes
of one tree level can be merged at once.  Levels are processed bottom-up; after each level the
inequality is rechecked exactly.
usage: python3 p2cert.py gpu w0 h0 w1 h1
       [CVAL=c] python3 p2cert.py export w0 h0 w1 h1 DEN OUTDIR R FILES"""
import os
import sys
import time
import pickle
import numpy as np
import certlib
from certlib import build_tree, factor_table
from st_twist import rep
from st_export import lp_solve, emit, write_modules
from pk_export import values

S = (0, 0, 2)
OFFS = [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]


def block(w, h):
    xs = range(-((w - 1) // 2), w // 2 + 1)
    ys = range(-((h - 1) // 2), h // 2 + 1)
    return [(i, j) for i in xs for j in ys]


def window(w0, h0, w1, h1):
    """W (sorted), constraints in the st_window format, transfer terms."""
    order = os.environ.get("ORDER", "ijt")            # lexicographic order of the coordinates
    perm = ["ijt".index(ch) for ch in order]
    W = sorted([(i, j, 0) for (i, j) in block(w0, h0)] + [(i, j, 1) for (i, j) in block(w1, h1)],
               key=lambda q: tuple(q[k] for k in perm))
    Wi = set(W)
    cons = []
    for (i, j, t) in W:
        tgt = rep((i, j, t + 1), S)
        if tgt not in Wi:
            continue
        vis, ivp = [], []
        for (dx, dy) in OFFS:
            r = rep((i + dx, j + dy, t), S)
            if r in Wi:
                vis.append((dx, dy)); ivp.append(r)
        if len(vis) >= 5:
            cons.append(((i, j, t), vis, ivp, tgt))
    terms = []
    for d in [(1, 0, 0), (0, 1, 0)]:
        terms.append((d, [q for q in W if (q[0] + d[0], q[1] + d[1], q[2]) in Wi]))  # in W order
    terms.append(((0, 0, 1), [(0, 0, 0)]))
    return W, cons, terms


def admissible(W, cons, chunk=1 << 22):
    """All assignments of W satisfying the (partial) constraints, by column-wise extension."""
    idx = {q: n for n, q in enumerate(W)}
    n = len(W)
    # constraints become checkable once all their cells (index < m) are assigned
    need = []
    for (b, vis, ivp, tgt) in cons:
        cells = [idx[b], idx[tgt]] + [idx[q] for q in ivp]
        need.append((max(cells), idx[b], idx[tgt], [idx[q] for q in ivp], 8 - len(vis)))
    P = np.zeros(1, dtype=np.int64)
    for m in range(n):
        P = np.concatenate([P, P | (1 << m)])
        for (mx, ib, it, iv, hid) in need:
            if mx != m:
                continue
            cnt = sum(((P >> k) & 1) for k in iv)
            cur, nxt = (P >> ib) & 1, (P >> it) & 1
            good = np.zeros(len(P), dtype=bool)
            for e in range(hid + 1):
                c = cnt + e
                good |= np.where(cur == 1, (c == 2) | (c == 3), c == 3).astype(np.int64) == nxt
            P = P[good]
    return np.sort(P)


def keys(P, W, pts, d):
    idx = {q: n for n, q in enumerate(W)}
    out = np.zeros(len(P), dtype=np.int64)
    for k, q in enumerate(pts):
        out |= ((P >> idx[rep((q[0] + d[0], q[1] + d[1], q[2] + d[2]), S)]) & 1) << k
    return out


def shape_name(a):
    return "x".join(str(v) for v in a)


def tree_leaves(t):
    return 1 if t[0] == 'leaf' else tree_leaves(t[1]) + tree_leaves(t[2])


def compress(tabs, K1, K0, used, slack):
    """Greedy bottom-up merging of tree nodes; tabs are modified in place; slack (int64 per row)
    is updated.  K1[tau], K0[tau]: + and - keys of table tau for every row."""
    for tau in range(len(tabs)):
        tab, k1, k0, u = tabs[tau], K1[tau], K0[tau], used[tau]
        n = int(np.log2(len(tab)))
        if n < 2:
            continue
        # const[c] at depth d: all used entries with key = c (mod 2^d) are equal; at depth n: True
        const_child = None
        for d in range(n - 1, -1, -1):
            M = 1 << d
            cls = np.arange(len(tab)) % M
            # current per-class: number of distinct used values (0, 1 or more)
            uk = np.nonzero(u)[0]
            vmin = np.full(M, np.iinfo(np.int64).max); vmax = np.full(M, np.iinfo(np.int64).min)
            np.minimum.at(vmin, cls[uk], tab[uk]); np.maximum.at(vmax, cls[uk], tab[uk])
            # mergeable: both children constant (at depth d+1: classes c and c + M)
            if const_child is None:
                okc = np.ones(M, dtype=bool)
            else:
                okc = const_child[:M] & const_child[M:2 * M]
            todo = okc & (vmin < vmax)
            if todo.any():
                c1, c0 = k1 % M, k0 % M
                lo = np.full(M, np.iinfo(np.int64).min); hi = np.full(M, np.iinfo(np.int64).max)
                same = c1 == c0
                half1 = slack // 2; half0 = slack - half1
                r = ~same
                np.minimum.at(hi, c1[r], tab[k1[r]] + half1[r])
                np.maximum.at(lo, c0[r], tab[k0[r]] - half0[r])
                # rows reading the class on both sides: after the merge their change is
                # tab[k0] - tab[k1] (independent of v); it must fit into the whole slack
                bad = np.zeros(M, dtype=bool)
                rs = np.nonzero(same & todo[c1])[0]
                viol = (tab[k0[rs]] - tab[k1[rs]]) > slack[rs]
                bad[c1[rs[viol]]] = True
                feas = todo & ~bad & (lo <= hi)
                # choose v: vmin or vmax if feasible, else the middle value clipped into [lo, hi]
                mid = np.clip(vmin // 2 + vmax // 2, lo, hi)
                v = np.where((lo <= vmin) & (vmin <= hi), vmin,
                             np.where((lo <= vmax) & (vmax <= hi), vmax, mid))
                sel = feas[cls] & u
                old = tab.copy()
                tab[sel] = v[cls[sel]]
                delta = tab - old
                slack -= delta[k1] - delta[k0]
                assert slack.min() >= 0, "compression broke the inequality"
            # constant classes at depth d after the merges
            uk = np.nonzero(u)[0]
            vmin = np.full(M, np.iinfo(np.int64).max); vmax = np.full(M, np.iinfo(np.int64).min)
            np.minimum.at(vmin, cls[uk], tab[uk]); np.maximum.at(vmax, cls[uk], tab[uk])
            const_child = okc & (vmin >= vmax)          # vmin > vmax: no used entries
            # unused entries take the class value, so that the tree collapses
            if const_child.any():
                fill = np.where(vmin <= vmax, vmin, 0)
                sel = const_child[cls] & ~u
                tab[sel] = fill[cls[sel]]
    return tabs


def gpu(shape):
    import torch
    sys.path.insert(0, "ext")
    from smooth_gpu import SmoothGPU
    W, cons, terms = window(*shape)
    t0 = time.time()
    pats = admissible(W, cons)
    idx = {q: n for n, q in enumerate(W)}
    np.save(f"logs/p2c_{shape_name(shape)}_pats.npy", pats)
    val = 0.5 * (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(np.float64)
    T = [(keys(pats, W, pts, (0, 0, 0)), keys(pats, W, pts, d), 1 << len(pts)) for d, pts in terms[:2]]
    print(f"shape {shape}: |W|={len(W)} cons={len(cons)} patterns={len(pats)} "
          f"vars={sum(t[2] for t in T)} ({time.time() - t0:.0f}s)", flush=True)
    ub, x = SmoothGPU(val, T).solve()
    print(f"RESULT p2c {shape}: upper bound {ub:.6f}", flush=True)
    np.save(f"logs/p2c_{shape_name(shape)}_gpu.npy", x)


def export(shape, DEN, outdir, R, FILES):
    assert DEN % 2 == 0
    W, cons, terms = window(*shape)
    certlib.NORM = lambda q: rep(q, S)
    sn = shape_name(shape)
    name, mod = f"certP2C{sn.replace('x', '')}", f"CertP2C{sn.replace('x', '')}"
    t0 = time.time()
    pats = admissible(W, cons)                        # bit order = W order (depends on ORDER)
    idx = {q: n for n, q in enumerate(W)}
    live = ((pats >> idx[(0, 0, 0)]) & 1).astype(np.int64)
    print(f"{name}: |W|={len(W)} patterns={len(pats)}", flush=True)
    xs = np.load(f"logs/p2c_{sn}_gpu.npy")          # tables in the layout of ORDER=ijt
    o_save = os.environ.get("ORDER"); os.environ["ORDER"] = "ijt"
    _, _, terms0 = window(*shape)
    if o_save is None:
        del os.environ["ORDER"]
    else:
        os.environ["ORDER"] = o_save
    parts, o0 = [], 0
    for (d, pts), (d0, pts0) in zip(terms[:2], terms0[:2]):
        assert d == d0 and sorted(pts) == sorted(pts0)
        n = len(pts)
        old = xs[o0:o0 + (1 << n)]; o0 += 1 << n
        kk = np.arange(1 << n)
        kold = np.zeros(1 << n, dtype=np.int64)
        for m, q in enumerate(pts):
            kold |= ((kk >> m) & 1) << pts0.index(q)
        parts.append(old[kold])
    xg = np.concatenate(parts + [np.array([0.0, 0.5])])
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
    K1 = [keys(pats, W, pts, dd) for dd, pts in terms]
    K0 = [keys(pats, W, pts, (0, 0, 0)) for dd, pts in terms]
    tabs, used = [], []
    for (dd, pts), o, k1, k0 in zip(terms, offs, K1, K0):
        tabs.append(np.round(x[o:o + (1 << len(pts))] * DEN).astype(np.int64))
        u = np.zeros(1 << len(pts), dtype=bool); u[k1] = True; u[k0] = True
        used.append(u)
    tot = DEN * live
    for tab, k1, k0 in zip(tabs, K1, K0):
        tot = tot + tab[k1] - tab[k0]
    Cmax = int(tot.max())
    C = max(Cmax, int(os.environ.get("CVAL", "0")))
    print(f"  rounded to 1/{DEN}: exact max {Cmax} = {Cmax / DEN:.7f}; certified value {C}/{DEN} "
          f"({time.time() - t0:.0f}s)", flush=True)
    before = [tree_leaves(build_tree([int(tb[k]) if uu[k] else None for k in range(len(tb))]))
              for tb, uu in zip(tabs, used)]
    slack = C - tot
    compress(tabs, K1, K0, used, slack)
    tot = DEN * live
    for tab, k1, k0 in zip(tabs, K1, K0):
        tot = tot + tab[k1] - tab[k0]
    assert int(tot.max()) <= C
    trees = [build_tree([int(tb[k]) if uu[k] else None for k in range(len(tb))])
             for tb, uu in zip(tabs, used)]
    after = [tree_leaves(t) for t in trees]
    print(f"  compression: leaves {before} -> {after}; exact max after {int(tot.max())} <= {C} "
          f"({time.time() - t0:.0f}s)", flush=True)
    # final exact check with the tables as the trees will evaluate them
    tot = DEN * live
    for (dd, pts), tr, k1, k0 in zip(terms, trees, K1, K0):
        tb = np.array(factor_table(pts, tr), dtype=np.int64)
        tot = tot + tb[k1] - tb[k0]
    assert int(tot.max()) <= C
    pickle.dump({"C": C, "D": DEN, "trees": trees}, open(f"logs/{name}.pkl", "wb"))
    if outdir == "-":
        return
    doc = (f"Period-2 certificate: phase 0 on a {shape[0]} x {shape[1]} block, phase 1 on a "
           f"{shape[2]} x {shape[3]} block; value {C}/{DEN}.")
    src = emit(name, W, cons, terms, trees, C, DEN, S, doc)
    comb = write_modules(outdir, name, mod, len(W), src, R, FILES)
    open(os.path.join(outdir, f"{mod}Combine.txt"), "w").write(comb)
    print(f"wrote {mod}: {len(src)} bytes, R={R}, files={FILES}, c/den={C}/{DEN}")


if __name__ == "__main__":
    mode = sys.argv[1]
    shape = tuple(int(a) for a in sys.argv[2:6])
    if mode == "gpu":
        gpu(shape)
    else:
        export(shape, int(sys.argv[6]), sys.argv[7], int(sys.argv[8]), int(sys.argv[9]))

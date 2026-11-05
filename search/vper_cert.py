"""Lean certificates: period-2 oscillators with vertical period p have density at most 1/2.

A period-2 oscillator invariant under (0, p) lives on a cylinder of circumference p.  The window
is three columns of the cylinder, all p rows, two generations (t = -1: x, t = 0: life x), in
column-major order (column, row, generation): after the left and middle columns the bound
live(middle) - p + h(L) - min h(R) closes most branches (2.6x fewer nodes than row-major at p = 4).  Constraints: life (generation -1 -> 0) and lifeBack (0 -> -1) at every cell,
neighbours taken modulo (0, p) (only the side columns lose neighbours).  Objective
den * x(0, 0, 0) with den = 2p, c = p, and transfers
  - time, one cell:     T(q) = -p q(0, 0, -1), turning 2p x(0,0,0) into p (x(0,0,0) + x(0,0,-1));
  - vertical, on the middle column rows 0 .. p - 2: T(q) = sum_j (p - 1 - j)(q(0,j,-1) + q(0,j,0)),
    turning that into the live cells of the middle column over both generations;
  - horizontal (1, 0, 0), on the left two columns: minus the heaviest-walk potential h of the
    column graph (vper_tight.c), so live(middle) - p + h(L) - h(R) <= 0 on every pattern.
The certificate is checked exactly here on every admissible pattern (cyclic words), then written
as Lean data with branch-and-bound prefix lemmas (gcert_export.emit / write_modules).
usage: python3 vper_cert.py P OUTDIR [R FILES]   (run from search/)"""
import os
import sys
import time
import numpy as np
from p2_family_core import tables
from p2_thin_colgen import row_codes
from p2_vperiod import cyclic_words
from certlib import keys
from gcert_export import write_modules, tree_defs_lean, OFFS
from certlib import build_tree, pt_lean, PEN, life_rule


def window(p):
    W = [(d, m, t) for d in (-1, 0, 1) for m in range(p) for t in (-1, 0)]   # column-major
    cons = []
    for m in range(p):
        for d in (-1, 0, 1):
            vis = [(dx, dy) for (dx, dy) in OFFS if -1 <= d + dx <= 1]
            for t, tgt in ((-1, 0), (0, -1)):            # life, then lifeBack
                ivp = [(d + dx, (m + dy) % p, t) for (dx, dy) in vis]
                cons.append(((d, m, t), vis, ivp, (d, m, tgt)))
    terms = [((1, 0, 0), [q for q in W if q[0] in (-1, 0)])]
    terms += [((0, 1, 0), [(0, j, t) for j in range(p - 1) for t in (-1, 0)])]
    terms += [((0, 0, 1), [(0, 0, -1)])]
    return W, cons, terms


def emit_v(name, W, cons, terms, trees, C, D, s, doc):
    """Lean data as gcert_export.emit, with one penalty step per (row, direction): the three
    constraints of a row and generation share one factor (0 where all hold, PEN otherwise)."""
    idx = {q: k for k, q in enumerate(W)}
    defs, tl = tree_defs_lean(name)
    lines, groups = [], {}
    for k, (b, vis, ivp, tgt) in enumerate(cons):
        ib, inext = idx[b], idx[tgt]
        ivis = [idx[q] for q in ivp]
        kd = ".lifeBack" if tgt[2] < b[2] else ".life"
        lines.append("def %s_con%d : LCon := { kind := %s, base := %s, vis := [%s], ib := %d, "
                     "inext := %d, ivis := [%s] }" % (name, k, kd, pt_lean(b),
                                                      ", ".join("(%d, %d)" % o for o in vis), ib,
                                                      inext, ", ".join(map(str, ivis))))
        groups.setdefault((b[1], b[2]), []).append((k, ib, inext, ivis, len(vis)))
    pen = []
    for key in sorted(groups):
        g = groups[key]
        U = sorted({i for (_, ib, inext, ivis, _) in g for i in [ib, inext] + ivis})
        pos = {u: m for m, u in enumerate(U)}
        vals = []
        for mm in range(1 << len(U)):
            bt = lambda u: (mm >> pos[u]) & 1
            good = all(any(life_rule(bt(ib), sum(bt(i) for i in ivis) + e) == bool(bt(inext))
                           for e in range(8 - nv + 1)) for (_, ib, inext, ivis, nv) in g)
            vals.append(0 if good else PEN)
        pen.append(([k for (k, *_ ) in g], U, build_tree(vals)))
    tl_terms = []
    for (d, pts), tr in zip(terms, trees):
        i0 = [idx[q] for q in pts]
        i1 = [idx[(q[0] + d[0], q[1] + d[1], q[2] + d[2])] for q in pts]
        assert i0 == sorted(i0) and i1 == sorted(i1)
        tl_terms.append("{ d := %s, pts := [%s], i0 := [%s], i1 := [%s],\n      tbl := %s }" % (
            pt_lean(d), ", ".join(pt_lean(q) for q in pts), ", ".join(map(str, i0)),
            ", ".join(map(str, i1)), tl(tr)))
    pen_l = ["{ U := [%s], cs := [%s], kids := [], out := ⟨[%s], %s⟩ }" % (
        ", ".join(map(str, U)), ", ".join(f"{name}_con{k}" for k in ks), ", ".join(map(str, U)), tl(tr))
        for ks, U, tr in pen]
    out = defs + [""] + lines + ["", f"/-- {doc} -/", f"def {name}Base : Cert where",
           "  W := [" + ", ".join(pt_lean(q) for q in W) + "]",
           f"  iorig := {idx[(0, 0, 0)]}",
           "  cons := [" + ", ".join(f"{name}_con{k}" for k in range(len(cons))) + "]",
           "  terms := [\n    " + ",\n    ".join(tl_terms) + "]",
           f"  c := {C}", f"  den := {D}", "",
           f"def {name} : GCert where", f"  base := {name}Base", f"  s := ({s[0]}, {s[1]})",
           "  extra := []",
           "  pen := [\n    " + ",\n    ".join(pen_l) + "]"]
    return "\n".join(out) + "\n"


def tree_eval_np(t, keys_):
    """Evaluate a decision tree (bit 0 first) at an array of keys."""
    out = np.zeros(len(keys_), dtype=np.int64)
    stack = [(t, np.arange(len(keys_)), 0)]
    while stack:
        node, sel, dpt = stack.pop()
        if node[0] == 'leaf':
            out[sel] = node[1]
            continue
        b = ((keys_[sel] >> dpt) & 1).astype(bool)
        stack.append((node[1], sel[~b], dpt + 1))
        stack.append((node[2], sel[b], dpt + 1))
    return out


def sparse_tree(ks, vs, nbits, depth=0):
    """Decision tree on bit depth, depth + 1, ... of the keys ks (sorted unique), values vs;
    keys not listed are don't-care."""
    if len(ks) == 0:
        return ('leaf', 0)
    if vs.min() == vs.max():
        return ('leaf', int(vs[0]))
    b = ((ks >> depth) & 1).astype(bool)
    return ('node', sparse_tree(ks[~b], vs[~b], nbits, depth + 1), sparse_tree(ks[b], vs[b], nbits, depth + 1))


def leaves(t):
    return 1 if t[0] == 'leaf' else leaves(t[1]) + leaves(t[2])


def main():
    p, outdir = int(sys.argv[1]), sys.argv[2]
    R = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    FILES = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    t0 = time.time()
    W3, ok, adm = tables()
    code = row_codes()
    W, cons, terms = window(p)
    idx = {q: k for k, q in enumerate(W)}
    w = cyclic_words(adm[code], p)
    P = np.zeros(len(w), dtype=np.int64)
    for m in range(p):
        for d in (-1, 0, 1):
            for tt, t in ((0, -1), (1, 0)):
                P |= ((w[:, m] >> (d + 1 + 3 * tt)) & 1) << idx[(d, m, t)]
    live = sum(((P >> idx[(0, m, t)]) & 1) for m in range(p) for t in (-1, 0))
    print(f"vertical period {p}: window {len(W)} cells, {len(cons)} constraints, {len(P)} patterns", flush=True)
    # heaviest-walk potential of the column graph
    dH, ptsH = terms[0]
    L, Rk = keys(P, W, ptsH, (0, 0, 0)), keys(P, W, ptsH, dH)
    uk, inv = np.unique(np.r_[L, Rk], return_inverse=True)
    src, dst, wt = inv[:len(P)], inv[len(P):], live - p
    o = np.argsort(dst, kind='stable')
    src, dst, wt = src[o], dst[o], wt[o]
    st = np.flatnonzero(np.r_[True, dst[1:] != dst[:-1]])
    tg = dst[st]
    h = np.zeros(len(uk), dtype=np.int64)
    for it in range(100000):
        best = np.maximum.reduceat(h[src] + wt, st)
        g = best > h[tg]
        if not g.any():
            break
        h[tg[g]] = best[g]
        assert h.max() <= 10 * p, "positive cycle: density above 1/2"
    print(f"  potential: {it} rounds, {len(uk)} column pairs, values {np.bincount(h).tolist()}", flush=True)
    D, C = 2 * p, p
    tH = sparse_tree(uk, -h, len(ptsH))
    trees = [tH]
    nv = 2 * (p - 1)                                   # vertical: sum_j (p-1-j)(q(0,j,-1) + q(0,j,0))
    coef = np.array([p - 1 - k // 2 for k in range(nv)], dtype=np.int64)
    mm = np.arange(1 << nv, dtype=np.int64)
    vt = sum(coef[k] * ((mm >> k) & 1) for k in range(nv))
    trees.append(sparse_tree(mm, vt, nv))
    trees.append(('node', ('leaf', 0), ('leaf', -p)))
    print(f"  horizontal transfer tree: {leaves(tH)} leaves", flush=True)
    # exact check on every admissible pattern, through the trees that are emitted
    tot = D * ((P >> idx[(0, 0, 0)]) & 1)
    for (d, pts), tr in zip(terms, trees):
        tot = tot + tree_eval_np(tr, keys(P, W, pts, d)) - tree_eval_np(tr, keys(P, W, pts, (0, 0, 0)))
    assert np.array_equal(tot, live - h[inv[len(P):]] + h[inv[:len(P)]])
    assert tot.max() <= C, f"certificate fails: {tot.max()} > {C}"
    print(f"  exact check: max {tot.max()} <= c = {C} on all {len(P)} patterns, "
          f"{int((tot == C).sum())} tight ({time.time() - t0:.0f}s)", flush=True)
    name, mod = f"certVper{p}", f"CertVper{p}"
    src_lean = emit_v(name, W, cons, terms, trees, C, D, (0, p),
                      f"Period-2 oscillators with vertical period {p}: density <= 1/2 (vper_cert.py).")
    os.makedirs(outdir, exist_ok=True)
    combine = write_modules(outdir, name, mod, len(W), src_lean, R, FILES)
    open(os.path.join(outdir, f"{mod}Combine.txt"), "w").write(combine)
    print(f"  wrote {mod}Data.lean ({len(src_lean) / 1e6:.1f} MB) and {FILES} prefix modules (R = {R})", flush=True)


if __name__ == '__main__':
    main()

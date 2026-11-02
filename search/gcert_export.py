"""Generalized certificates (GolDensity/General.lean) for two new kinds of results:

  cyl A DIR   oscillators with a period vector (A, 0) (DIR = h) or (0, A) (DIR = v): a window of
              3 rows x 2 generations wrapping once around the cylinder; constraint neighbours are
              taken modulo the period vector.  Expected value 1/2.
  act         density versus activity on the 3x3x2 window: objective 20 P(0) - [P(0) != P(0 - e3)],
              certified value 10, i.e. density <= 1/2 + activity / 20.
  twist2 A B CST OUTDIR D   period-2 oscillators invariant under the translation (A, B): the twisted
              window of twist.py with lifeBack constraints (period2=True); value CST.
              (twist and twist2 take an optional last argument K: the transfer along e split into
              tables on K consecutive representatives, twist.py split=K.  For twist2 with value
              1/2, K = pot takes the transfer from the heaviest-walk potential of the transfer
              graph instead of the LP (pot_trees); environment R, FILES set the prefix split.)

Admissible patterns are enumerated with the wrapped constraints, the LP optimum is reconstructed
exactly (exact_lp.py), checked exactly, and written as Lean data plus branch-and-bound prefix
lemmas.  usage: python3 gcert_export.py cyl 3 h ../GolDensity/Certs
                python3 gcert_export.py act ../GolDensity/Certs
                python3 gcert_export.py twist2 4 1 1/2 ../GolDensity/Certs 5"""
import math
import os
import sys
from fractions import Fraction as F
import numpy as np
import certlib
from certlib import keys, build_tree, factor_table, tree_lean, pt_lean, PEN, life_rule
from exact_lp import exact_cert

OFFS = [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]   # = offsetList


def build_tree_np(vals, none):
    """build_tree for an int64 array with don't-care entries equal to none."""
    known = vals[vals != none]
    if len(known) == 0:
        return ('leaf', 0)
    if known.min() == known.max():
        return ('leaf', int(known[0]))
    return ('node', build_tree_np(vals[0::2], none), build_tree_np(vals[1::2], none))


def dense_table(tree, n):
    """factor_table as an int64 array: entry m is the tree at the bits of m (bit 0 decided first)."""
    if tree[0] == 'leaf':
        return np.full(1 << n, tree[1], dtype=np.int64)
    out = np.empty(1 << n, dtype=np.int64)
    out[0::2] = dense_table(tree[1], n - 1)
    out[1::2] = dense_table(tree[2], n - 1)
    return out


def window(kind, A=None, direction=None):
    """W sorted by (t, j, i); constraints as (base, vis, ivis-points, target)."""
    if kind == "cyl":
        I = range(A) if direction == "h" else range(-1, 2)
        J = range(-1, 2) if direction == "h" else range(A)
        wrap = (lambda i, j: (i % A, j)) if direction == "h" else (lambda i, j: (i, j % A))
        inside = (lambda i, j: -1 <= j <= 1) if direction == "h" else (lambda i, j: -1 <= i <= 1)
    else:
        I, J = range(-1, 2), range(-1, 2)
        wrap = lambda i, j: (i, j)
        inside = lambda i, j: -1 <= i <= 1 and -1 <= j <= 1
    W = [(i, j, t) for t in (-1, 0) for j in J for i in I]
    cons = []
    for (i, j, t) in W:
        if t != -1:
            continue
        vis, ivp = [], []
        for (dx, dy) in OFFS:
            if inside(i + dx, j + dy):
                vis.append((dx, dy))
                wi, wj = wrap(i + dx, j + dy)
                ivp.append((wi, wj, -1))
        cons.append(((i, j, -1), vis, ivp, (i, j, 0)))
    Ws = set(W)
    terms = []
    for d in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        sup = [q for q in W if (q[0] + d[0], q[1] + d[1], q[2] + d[2]) in Ws]
        if sup:
            terms.append((d, sup))
    return W, cons, terms


def admissible(W, cons):
    idx = {q: k for k, q in enumerate(W)}
    n = len(W)
    P = np.arange(1 << n, dtype=np.int64)
    bit = lambda k: (P >> k) & 1
    ok = np.ones(len(P), dtype=bool)
    for (b, vis, ivp, tgt) in cons:
        cnt = sum(bit(idx[q]) for q in ivp)
        cur, nxt = bit(idx[b]), bit(idx[tgt])
        good = np.zeros(len(P), dtype=bool)
        for e in range(8 - len(vis) + 1):
            c = cnt + e
            good |= np.where(cur == 1, (c == 2) | (c == 3), c == 3).astype(np.int64) == nxt
        ok &= good
    return P[ok]


def tree_defs_lean(name):
    defs = []

    def leaves(t):
        return 1 if t[0] == 'leaf' else leaves(t[1]) + leaves(t[2])

    def go(t):
        if t[0] == 'leaf':
            v = t[1]
            return f".leaf {v}" if v >= 0 else f".leaf ({v})"
        body = f".node ({go(t[1])}) ({go(t[2])})"
        if leaves(t) > 256:
            nm = f"{name}_t{len(defs)}"
            defs.append(f"def {nm} : VTree := {body}")
            return nm
        return body
    return defs, go


def emit(name, W, cons, terms, trees, C, D, s, extra, doc):
    idx = {q: k for k, q in enumerate(W)}
    defs, tl = tree_defs_lean(name)
    lines, pen = [], []
    for k, (b, vis, ivp, tgt) in enumerate(cons):
        ib, inext = idx[b], idx[tgt]
        ivis = [idx[q] for q in ivp]
        kd = ".lifeBack" if tgt[2] < b[2] else ".life"        # lifeBack: the target is one generation down
        lines.append("def %s_con%d : LCon := { kind := %s, base := %s, vis := [%s], ib := %d, "
                     "inext := %d, ivis := [%s] }" % (name, k, kd, pt_lean(b),
                                                      ", ".join("(%d, %d)" % o for o in vis), ib,
                                                      inext, ", ".join(map(str, ivis))))
        scope = sorted(set([ib, inext] + ivis))
        pos = {g: m for m, g in enumerate(scope)}
        vals = []
        for m in range(1 << len(scope)):
            bt = lambda g: (m >> pos[g]) & 1
            cnt = sum(bt(i) for i in ivis)
            ok = any(life_rule(bt(ib), cnt + e) == bool(bt(inext)) for e in range(8 - len(vis) + 1))
            vals.append(0 if ok else PEN)
        pen.append((k, scope, build_tree(vals)))
    tl_terms = []
    for (d, pts), tr in zip(terms, trees):
        i0 = [idx[q] for q in pts]
        i1 = [idx[(q[0] + d[0], q[1] + d[1], q[2] + d[2])] for q in pts]
        assert i0 == sorted(i0) and i1 == sorted(i1)
        tl_terms.append("{ d := %s, pts := [%s], i0 := [%s], i1 := [%s],\n      tbl := %s }" % (
            pt_lean(d), ", ".join(pt_lean(q) for q in pts), ", ".join(map(str, i0)),
            ", ".join(map(str, i1)), tl(tr)))
    pen_l = ["{ U := [%s], cs := [%s_con%d], kids := [], out := ⟨[%s], %s⟩ }" % (
        ", ".join(map(str, sc)), name, k, ", ".join(map(str, sc)), tl(tr)) for k, sc, tr in pen]
    out = defs + [""] + lines + ["", f"/-- {doc} -/", f"def {name}Base : Cert where",
           "  W := [" + ", ".join(pt_lean(q) for q in W) + "]",
           f"  iorig := {idx[(0, 0, 0)]}",
           "  cons := [" + ", ".join(f"{name}_con{k}" for k in range(len(cons))) + "]",
           "  terms := [\n    " + ",\n    ".join(tl_terms) + "]",
           f"  c := {C}", f"  den := {D}", "",
           f"def {name} : GCert where", f"  base := {name}Base", f"  s := ({s[0]}, {s[1]})",
           f"  extra := [{extra}]",
           "  pen := [\n    " + ",\n    ".join(pen_l) + "]"]
    return "\n".join(out) + "\n"


def write_modules(outdir, name, mod, n, src, R, FILES):
    hdr = ("import GolDensity.General\n\nset_option maxRecDepth 100000\n\n/-! Certificate data "
           "(generated by `search/gcert_export.py`). -/\n\n")
    open(os.path.join(outdir, f"{mod}Data.lean"), "w").write(hdr + src)
    per = (1 << R) // FILES
    for f in range(FILES):
        L = ["import GolDensity.General", f"import GolDensity.Certs.{mod}Data", "",
             "set_option maxRecDepth 100000", "",
             f"/-! Branch-and-bound prefix lemmas {f * per}–{(f + 1) * per - 1} for `{name}`. -/", ""]
        for k in range(f * per, (f + 1) * per):
            bits = ", ".join("true" if (k >> (R - 1 - i)) & 1 else "false" for i in range(R))
            L += ["set_option maxHeartbeats 0 in",
                  f"theorem {name}_p{k} : bdfs {name}.base.c {n - R} {R} "
                  f"(applyMPrefix 0 [{bits}] {name}.mfactors) = true := by", "  decide +kernel", ""]
        open(os.path.join(outdir, f"{mod}Bnb{f}.lean"), "w").write("\n".join(L))
    inner = "_ | ⟨_, _⟩"
    for i in reversed(range(R)):
        inner = f"_ | ⟨v{i}, {inner}⟩"
    return "\n".join([
        f"theorem {name}_bnb : bdfs {name}.base.c {name}.base.W.length 0 {name}.mfactors = true := by",
        f"  show bdfs {name}.base.c ({n - R} + {R}) 0 {name}.mfactors = true",
        f"  refine bdfs_of_prefixes _ {n - R} {R} 0 _ (fun l hl => ?_)",
        f"  rcases l with {inner} <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega",
        "  " + " <;> ".join(f"cases v{i}" for i in range(R)),
        "  exacts [" + ", ".join(f"{name}_p{k}" for k in range(1 << R)) + "]"]) + "\n"


def main():
    kind = sys.argv[1]
    if kind in ("twist", "twist2"):
        from twist import twist_window
        A, B, cst, outdir = int(sys.argv[2]), int(sys.argv[3]), F(sys.argv[4]), sys.argv[5]
        Dw = int(sys.argv[6]) if len(sys.argv) > 6 else None
        pot = len(sys.argv) > 7 and sys.argv[7] == "pot"
        Ks = int(sys.argv[7]) if len(sys.argv) > 7 and not pot else None
        W, cons, terms, _ = twist_window(A, B, Dw, period2=(kind == "twist2"), split=Ks)
        tag = f"{A}_{B}".replace("-", "m").replace('_', 'x')
        pre = "Tw" if kind == "twist" else "TwP2"
        name, mod, s = f"cert{pre}{tag}", f"Cert{pre}{tag}", (A, B)
        kind = "twist"
    elif kind == "cyl":
        A, direction, outdir = int(sys.argv[2]), sys.argv[3], sys.argv[4]
        W, cons, terms = window("cyl", A, direction)
        name, mod = f"certCyl{direction.upper()}{A}", f"CertCyl{direction.upper()}{A}"
        pot = False
        s = (A, 0) if direction == "h" else (0, A)
    else:
        pot = False
        outdir = sys.argv[2]
        W, cons, terms = window("act")
        name, mod, s = "certAct", "CertAct", (0, 0)
    pats = admissible(W, cons)
    idx = {q: k for k, q in enumerate(W)}
    live = ((pats >> idx[(0, 0, 0)]) & 1).astype(np.int64)
    if kind == "twist":
        val, cstar = live, cst
    elif kind == "cyl":
        val, cstar = live, F(1, 2)
    else:
        below = ((pats >> idx[(0, 0, -1)]) & 1).astype(np.int64)
        val, cstar = 20 * live - np.abs(live - below), F(10)
    print(f"{name}: |W|={len(W)} patterns={len(pats)}", flush=True)
    if pot:
        trees, D, C, K, extra = pot_trees(W, terms, pats, idx, cstar)
    else:
        trees, D, C, K, extra = lp_trees(kind, W, cons, terms, pats, val, cstar, idx, name)
    # independent exact check with the trees
    if kind in ("cyl", "twist"):
        tot = D * live.astype(object)
    else:
        tot = (D * live - K * np.abs(live - ((pats >> idx[(0, 0, -1)]) & 1))).astype(object)
    for (dd, pts), tr in zip(terms, trees):
        dense = dense_table(tr, len(pts)).astype(object)
        tot = tot + dense[keys(pats, W, pts, dd)] - dense[keys(pats, W, pts, (0, 0, 0))]
    print("exact check: max", max(tot), "<= C", C, max(tot) <= C, flush=True)
    assert max(tot) <= C
    doc = (f"Cylinder certificate: period vector {s}, value {F(C, D)}." if kind in ("cyl", "twist") else
           f"Activity certificate on the 3×3×2 window: c/den = {F(C, D)}, K/den = {F(K, D)}.")
    src = emit(name, W, cons, terms, trees, C, D, s, extra, doc)
    n = len(W)
    R = int(os.environ.get("R", min(6, n - 4)))
    FILES = int(os.environ.get("FILES", 4 if n >= 18 else 1))
    comb = write_modules(outdir, name, mod, n, src, R, FILES)
    open(os.path.join(outdir, f"{mod}Combine.txt"), "w").write(comb)
    print(f"wrote {mod}: {len(src)} bytes, R={R}, files={FILES}, c/den={F(C, D)}, K={K}")


def pot_trees(W, terms, pats, idx, cstar):
    """Period-2 twisted window, value 1/2, without LP: the transfer along e is minus the heaviest-walk
    potential p of the transfer graph (states: the cells of a pattern on the support, edges: admissible
    patterns from the support to its shift by e, weight: live cells at the centre over both generations
    minus 1), so that wt - 1 + p(src) - p(dst) <= 0 on every edge; the table in time is minus the centre
    cell of generation -1, which turns the objective 2 x(0, 0, 0) (den = 2) into the sum over both
    generations.  p exists iff no cycle has positive weight; for (S, 1) with D = S + 1 the transfer graph
    is the de Bruijn graph of p2_vector_maxmean.py with the off-centre partial constraints."""
    assert cstar == F(1, 2) and [dd for dd, _ in terms] == [terms[0][0], (0, 0, 1)]
    dd, pts = terms[0]
    src, dst = keys(pats, W, pts, (0, 0, 0)), keys(pats, W, pts, dd)
    wt = ((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, -1)]) & 1) - 1
    o = np.argsort(dst, kind='stable')
    src, dst, wt = src[o], dst[o], wt[o]
    st = np.flatnonzero(np.r_[True, dst[1:] != dst[:-1]])
    tg = dst[st]
    h = np.zeros(1 << len(pts), dtype=np.int64)
    for it in range(1 << 16):
        best = np.maximum.reduceat(h[src] + wt, st)
        g = best > h[tg]
        if not g.any():
            break
        h[tg[g]] = best[g]
        assert h.max() <= 1000, "positive cycle: no potential, the value exceeds 1/2"
    used = np.unique(np.r_[src, dst])
    print(f"potential: fixed point after {it} iterations, {len(used)} states, values "
          f"{np.bincount(h[used]).tolist()}", flush=True)
    full = np.full(1 << len(pts), 1, dtype=np.int64)          # 1: unused state
    full[used] = -h[used]
    ctr = terms[1][1].index((0, 0, -1))
    tt = build_tree([-((m >> ctr) & 1) for m in range(1 << len(terms[1][1]))])
    return [build_tree_np(full, 1), tt], 2, 1, 0, ""


def lp_trees(kind, W, cons, terms, pats, val, cstar, idx, name):
    pkl = f"logs/{name}.pkl"
    ok = exact_cert(W, cons, terms, cstar, tol=1e-6, DEN=10 ** 6, out=pkl, pats=pats, val=val)
    assert ok, "exact reconstruction failed"
    import pickle
    d = pickle.load(open(pkl, "rb"))
    hx, Lden, offs = d["h"], d["L"], d["offs"]
    # integer certificate: Lden * (val + delta h) <= Lden * cstar
    if kind in ("cyl", "twist"):
        D = Lden * cstar.denominator // math.gcd(Lden, cstar.denominator)
        C, extra, K = int(cstar * D), "", 0
        scale = D
    else:
        scale = Lden                       # den = 20 L, K = L, c = 10 L
        D, K, C = 20 * Lden, Lden, 10 * Lden
        extra = f"⟨[{idx[(0, 0, -1)]}, {idx[(0, 0, 0)]}], flipTree {K}⟩"
    trees = []
    for (dd, pts), o in zip(terms, offs):
        used = set(keys(pats, W, pts, dd).tolist()) | set(keys(pats, W, pts, (0, 0, 0)).tolist())
        full = [None] * (1 << len(pts))
        for kk in used:
            v = hx[o + kk - 1] * scale
            assert v.denominator == 1
            full[kk] = int(v)
        trees.append(build_tree(full))
    return trees, D, C, K, extra

if __name__ == "__main__":
    main()

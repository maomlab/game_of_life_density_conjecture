"""Space-time certificates (GolDensity/SpaceTime.lean) for oscillators with a space-time period
vector S = (a, b, k): life^[k] x is the translate of x by (a, b).

The window is k layers of a w x h block (st_twist.py); constraint targets and neighbours, and the
cells of the transfer tables, are taken modulo S.  The window is ordered by the two functionals
(k i - a t, k j - b t), which vanish on S; for primitive S this order is a translation-invariant
total order on the classes, so every transfer keeps the window order (as the branch-and-bound
checker requires).  If the LP value is below 1/2 the interior-point solution is rounded;
otherwise the optimum 1/2 is reconstructed exactly (exact_lp.py).
For a non-primitive S (such as (2, 0, 2)) no window order is kept by every transfer; the window
is then ordered generation by generation, and the Lean side re-keys the factors whose cells are
out of order (GolDensity/SpaceTimeR.lean, `SCert.soundR`).
usage: python3 st_export.py a b k w h ../GolDensity/Certs [c]   (default c = 1/2)"""
import math
import os
import sys
import pickle
from fractions import Fraction as F
import numpy as np
import scipy.sparse as sp
import certlib
from certlib import keys, build_tree, factor_table, pt_lean, PEN, life_rule
from gcert_export import admissible, tree_defs_lean
from exact_lp import exact_cert
from st_twist import st_window, rep


REKEY = False


def tag_of(a, b, k):
    return f"{a}x{b}x{k}".replace("-", "m")


def ordered_window(S, w, h):
    a, b, k = S
    W, cons, terms = st_window(S, w, h)
    if math.gcd(math.gcd(a, b), k) == 1:
        key = lambda q: (k * q[0] - a * q[2], k * q[1] - b * q[2])
    else:
        key = lambda q: (q[2], q[0], q[1])
    assert len({key(q) for q in W}) == len(W)
    W = sorted(W, key=key)
    terms = [(d, sorted(pts, key=key)) for d, pts in terms]
    return W, cons, terms


def lp_solve(W, cons, terms, pats, val, bounds=None):
    import highspy
    N = len(pats)
    offs, nv = [], 1
    for d, pts in terms:
        offs.append(nv)
        nv += 1 << len(pts)
    r = np.arange(N)
    rows = [r]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
    for (d, pts), o in zip(terms, offs):
        rows += [r, r]; cols += [o + keys(pats, W, pts, d), o + keys(pats, W, pts, (0, 0, 0))]
        vals += [np.ones(N), -np.ones(N)]
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                      shape=(N, nv))
    A.sum_duplicates(); A.eliminate_zeros()
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    h.setOptionValue("ipm_optimality_tolerance", 1e-10)
    inf = highspy.kHighsInf
    lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = N
    cost = np.zeros(nv); cost[0] = 1
    lo = np.full(nv, -20.0); hi = np.full(nv, 20.0)
    if bounds is not None:
        lo[1:], hi[1:] = bounds
    lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val.astype(float)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32); lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h.passModel(lp); h.run()
    return np.array(h.getSolution().col_value), offs


def emit(name, W, cons, terms, trees, C, D, S, doc):
    idx = {q: n for n, q in enumerate(W)}
    norm = lambda q: rep(q, S)
    defs, tl = tree_defs_lean(name)
    lines, pen = [], []
    for n, (b, vis, ivp, tgt) in enumerate(cons):
        ib, inext = idx[b], idx[tgt]
        ivis = [idx[q] for q in ivp]
        lines.append("def %s_con%d : LCon := { kind := .life, base := %s, vis := [%s], ib := %d, "
                     "inext := %d, ivis := [%s] }" % (name, n, pt_lean(b),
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
        pen.append((n, scope, build_tree(vals)))
    tl_terms = []
    for (d, pts), tr in zip(terms, trees):
        i0 = [idx[q] for q in pts]
        i1 = [idx[norm((q[0] + d[0], q[1] + d[1], q[2] + d[2]))] for q in pts]
        assert i0 == sorted(i0) and len(set(i1)) == len(i1)
        assert REKEY or i1 == sorted(i1)
        tl_terms.append("{ d := %s, pts := [%s], i0 := [%s], i1 := [%s],\n      tbl := %s }" % (
            pt_lean(d), ", ".join(pt_lean(q) for q in pts), ", ".join(map(str, i0)),
            ", ".join(map(str, i1)), tl(tr)))
    pen_l = ["{ U := [%s], cs := [%s_con%d], kids := [], out := ⟨[%s], %s⟩ }" % (
        ", ".join(map(str, sc)), name, n, ", ".join(map(str, sc)), tl(tr)) for n, sc, tr in pen]
    out = defs + [""] + lines + ["", f"/-- {doc} -/", f"def {name}Base : Cert where",
           "  W := [" + ", ".join(pt_lean(q) for q in W) + "]",
           f"  iorig := {idx[(0, 0, 0)]}",
           "  cons := [" + ", ".join(f"{name}_con{n}" for n in range(len(cons))) + "]",
           "  terms := [\n    " + ",\n    ".join(tl_terms) + "]",
           f"  c := {C}", f"  den := {D}", "",
           f"def {name} : SCert where", f"  base := {name}Base", f"  S := ({S[0]}, {S[1]}, {S[2]})",
           "  pen := [\n    " + ",\n    ".join(pen_l) + "]"]
    return "\n".join(out) + "\n"


def write_modules(outdir, name, mod, n, src, R, FILES):
    imp = "import GolDensity.SpaceTimeR" if REKEY else "import GolDensity.SpaceTime"
    mf = "mfactorsR" if REKEY else "mfactors"
    hdr = (imp + "\n\nset_option maxRecDepth 100000\n\n/-! Certificate data "
           "(generated by `search/st_export.py`). -/\n\n")
    open(os.path.join(outdir, f"{mod}Data.lean"), "w").write(hdr + src)
    per = (1 << R) // FILES
    for f in range(FILES):
        L = [imp, f"import GolDensity.Certs.{mod}Data", "",
             "set_option maxRecDepth 100000", "",
             f"/-! Branch-and-bound prefix lemmas {f * per}–{(f + 1) * per - 1} for `{name}`. -/", ""]
        for m in range(f * per, (f + 1) * per):
            bits = ", ".join("true" if (m >> (R - 1 - i)) & 1 else "false" for i in range(R))
            L += ["set_option maxHeartbeats 0 in",
                  f"theorem {name}_p{m} : bdfs {name}.base.c {n - R} {R} "
                  f"(applyMPrefix 0 [{bits}] {name}.{mf}) = true := by", "  decide +kernel", ""]
        open(os.path.join(outdir, f"{mod}Bnb{f}.lean"), "w").write("\n".join(L))
    inner = "_ | ⟨_, _⟩"
    for i in reversed(range(R)):
        inner = f"_ | ⟨v{i}, {inner}⟩"
    return "\n".join([
        f"theorem {name}_bnb : bdfs {name}.base.c {name}.base.W.length 0 {name}.{mf} = true := by",
        f"  show bdfs {name}.base.c ({n - R} + {R}) 0 {name}.{mf} = true",
        f"  refine bdfs_of_prefixes _ {n - R} {R} 0 _ (fun l hl => ?_)",
        f"  rcases l with {inner} <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega",
        "  " + " <;> ".join(f"cases v{i}" for i in range(R)),
        "  exacts [" + ", ".join(f"{name}_p{m}" for m in range(1 << R)) + "]"]) + "\n"


def main():
    a, b, k, w, h = map(int, sys.argv[1:6])
    outdir = sys.argv[6]
    cstar = F(sys.argv[7]) if len(sys.argv) > 7 else F(1, 2)
    S = (a, b, k)
    global REKEY
    REKEY = math.gcd(math.gcd(a, b), k) != 1
    certlib.NORM = lambda q: rep(q, S)
    W, cons, terms = ordered_window(S, w, h)
    tag = tag_of(a, b, k) + ("" if (w, h, cstar) == (3, 3, F(1, 2)) else f"w{w}{h}")
    name, mod = f"certST{tag}", f"CertST{tag}"
    pats = admissible(W, cons)
    idx = {q: n for n, q in enumerate(W)}
    live = ((pats >> idx[(0, 0, 0)]) & 1).astype(np.int64)
    x, offs = lp_solve(W, cons, terms, pats, live)
    print(f"{name}: |W|={len(W)} patterns={len(pats)} LP={x[0]:.9f}", flush=True)
    assert x[0] < float(cstar) + 1e-7, "LP value above the target"
    if x[0] < float(cstar) - 1e-4:
        DEN = 10 ** 6
        hx = [F(int(round(v * DEN)), DEN) for v in x[1:]]
        D = DEN * cstar.denominator
        scale = D
    else:
        pkl = f"logs/{name}.pkl"
        ok = exact_cert(W, cons, terms, cstar, tol=1e-6, DEN=10 ** 6, out=pkl, pats=pats, val=live)
        assert ok, "exact reconstruction failed"
        d = pickle.load(open(pkl, "rb"))
        hx, Lden, offs = d["h"], d["L"], d["offs"]
        D = Lden * cstar.denominator // math.gcd(Lden, cstar.denominator)
        scale = D
    C = int(cstar * D)
    trees = []
    for (dd, pts), o in zip(terms, offs):
        used = set(keys(pats, W, pts, dd).tolist()) | set(keys(pats, W, pts, (0, 0, 0)).tolist())
        full = [None] * (1 << len(pts))
        for kk in used:
            v = hx[o + kk - 1] * scale
            assert v.denominator == 1
            full[kk] = int(v)
        trees.append(build_tree(full))
    tot = D * live.astype(object)
    for (dd, pts), tr in zip(terms, trees):
        dense = factor_table(pts, tr)
        k1, k0 = keys(pats, W, pts, dd), keys(pats, W, pts, (0, 0, 0))
        tot = tot + np.array([dense[u] - dense[v] for u, v in zip(k1, k0)], dtype=object)
    print("exact check: max", max(tot), "<= C", C, max(tot) <= C)
    assert max(tot) <= C
    doc = f"Space-time certificate: life^[{k}] x is x translated by ({a}, {b}); value {F(C, D)}."
    src = emit(name, W, cons, terms, trees, C, D, S, doc)
    n = len(W)
    R = min(6, n - 4)
    FILES = 4 if n >= 18 else 1
    comb = write_modules(outdir, name, mod, n, src, R, FILES)
    open(os.path.join(outdir, f"{mod}Combine.txt"), "w").write(comb)
    print(f"wrote {mod}: {len(src)} bytes, R={R}, files={FILES}, c/den={F(C, D)}")


if __name__ == "__main__":
    main()

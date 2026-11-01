"""Generic search for local weighting certificates and export to Lean (GolDensity.Checker).

Window W: list of space-time points (i, j, t).  Constraints: ('life', base, vis) or
(('deg', m), base, vis), with vis the visible neighbour offsets (sublist of OFFSETS, in order).
Terms: (d, pts): vector d and sub-window pts with pts ⊆ W and pts + d ⊆ W.
The LP finds tables h_k minimising c subject to, for every admissible pattern P on W,
    P(0) + sum_k h_k(P|pts_k + d_k) - h_k(P|pts_k) <= c.
"""
import itertools, sys, time
from fractions import Fraction as F
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

OFFSETS = [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]

def add(p, q):
    return tuple(a + b for a, b in zip(p, q))

def life_rule(alive, k):
    return (k == 2 or k == 3) if alive else (k == 3)

def full_constraints(W, kind='life', partial=True):
    """All life constraints (or deg constraints) supported by the window."""
    Ws = set(W)
    cons = []
    for b in W:
        if kind == 'life':
            if add(b, (0, 0, 1)) not in Ws:
                continue
            if b not in Ws:
                continue
        vis = [o for o in OFFSETS if add(b, (o[0], o[1], 0)) in Ws]
        if kind == 'life' and not partial and len(vis) < 8:
            continue
        cons.append((kind, b, vis))
    return cons

def admissible_patterns(W, cons, P=None):
    """Vectorised enumeration: returns int64 array of admissible bitmasks over W (among the
    candidates P if given, else among all 2^|W| bitmasks)."""
    n = len(W)
    idx = {q: k for k, q in enumerate(W)}
    if P is None:
        P = np.arange(1 << n, dtype=np.int64)
    ok = np.ones(len(P), dtype=bool)
    bit = lambda k: ((P >> k) & 1).astype(np.int64)
    for kind, b, vis in cons:
        cnt = np.zeros(len(P), dtype=np.int64)
        for o in vis:
            cnt += bit(idx[add(b, (o[0], o[1], 0))])
        cur = bit(idx[b])
        hid = 8 - len(vis)
        if kind in ('life', 'lifew'):
            nxt = bit(idx[add(b, (0, 0, 1) if kind == 'life' else (0, 0, -1))])
            good = np.zeros(len(P), dtype=bool)
            for e in range(hid + 1):
                c = cnt + e
                alive_next = np.where(cur == 1, (c == 2) | (c == 3), c == 3)
                good |= (alive_next.astype(np.int64) == nxt)
            ok &= good
        else:
            m = kind[1]
            ok &= (cur == 0) | (cnt <= m)
    return P[ok]

# Normalisation of window references: identity, or the representative modulo a space-time
# period vector (st_export.py).
NORM = None

def keys(P, W, pts, d):
    idx = {q: k for k, q in enumerate(W)}
    out = np.zeros(len(P), dtype=np.int64)
    for k, q in enumerate(pts):
        r = add(q, d)
        out |= ((P >> idx[NORM(r) if NORM else r]) & 1) << k
    return out

def solve_lp(W, cons, terms, value_pt=(0, 0, 0), bound=None, verbose=True, method='highs'):
    t0 = time.time()
    pats = admissible_patterns(W, cons)
    idx = {q: k for k, q in enumerate(W)}
    N = len(pats)
    # variable layout: [c] + for each term: table over 2^|pts|
    offs = []
    nv = 1
    for d, pts in terms:
        offs.append(nv)
        nv += 1 << len(pts)
    rows, cols, vals = [], [], []
    r = np.arange(N)
    rows.append(r); cols.append(np.zeros(N, dtype=np.int64)); vals.append(-np.ones(N))
    for (d, pts), o in zip(terms, offs):
        k1 = keys(pats, W, pts, d); k0 = keys(pats, W, pts, (0, 0, 0))
        rows += [r, r]; cols += [o + k1, o + k0]; vals += [np.ones(N), -np.ones(N)]
    A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv))
    A.sum_duplicates()
    rhs = -((pats >> idx[value_pt]) & 1).astype(float)
    cost = np.zeros(nv); cost[0] = 1
    bnds = [(None, None)] + [(-bound, bound) if bound else (None, None)] * (nv - 1)
    res = linprog(cost, A_ub=A, b_ub=rhs, bounds=bnds, method=method)
    if verbose:
        print(f"|W|={len(W)} patterns={N} vars={nv} LP c={res.fun:.8f} ({time.time()-t0:.1f}s)", flush=True)
    return res, pats, offs

def rationalize(W, cons, terms, x, offs, pats, c_target, dens=(1, 2, 3, 4, 6, 8, 12, 13, 24, 26, 39, 52, 60, 120, 240, 720)):
    """Find a denominator D and integer tables with the inequality verified exactly
    (scaled: D*P(0) + sum deltas <= C)."""
    idx = {q: k for k, q in enumerate(W)}
    for D in dens:
        C = c_target * D
        if C.denominator != 1:
            continue
        C = int(C)
        tables = []
        for (d, pts), o in zip(terms, offs):
            tables.append(np.round(x[o:o + (1 << len(pts))] * D).astype(np.int64))
        tot = D * ((pats >> idx[(0, 0, 0)]) & 1)
        for (d, pts), t in zip(terms, tables):
            tot = tot + t[keys(pats, W, pts, d)] - t[keys(pats, W, pts, (0, 0, 0))]
        if tot.max() <= C:
            return D, C, tables
    return None

def build_tree(vals):
    """vals: list indexed by key (bit 0 = first point). None = don't care. Returns nested tuple."""
    known = [v for v in vals if v is not None]
    if not known:
        return ('leaf', 0)
    if all(v == known[0] for v in known):
        return ('leaf', known[0])
    return ('node', build_tree(vals[0::2]), build_tree(vals[1::2]))

def tree_lean(t):
    if t[0] == 'leaf':
        v = t[1]
        return f".leaf {v}" if v >= 0 else f".leaf ({v})"
    return f".node ({tree_lean(t[1])}) ({tree_lean(t[2])})"

def pt_lean(q):
    return "(" + ", ".join(str(a) for a in q) + ")"

def emit_lean(name, W, cons, terms, tables, C, D, used_keys=None, doc=""):
    idx = {q: k for k, q in enumerate(W)}
    lines = []
    lines.append(f"/-- {doc} -/")
    lines.append(f"def {name} : Cert where")
    lines.append("  W := [" + ", ".join(pt_lean(q) for q in W) + "]")
    lines.append(f"  iorig := {idx[(0, 0, 0)]}")
    cl = []
    for kind, b, vis in cons:
        kl = ".life" if kind == 'life' else f"(.deg {kind[1]})"
        inext = idx.get(add(b, (0, 0, 1)), 0) if kind == 'life' else 0
        ivis = [idx[add(b, (o[0], o[1], 0))] for o in vis]
        cl.append("{ kind := %s, base := %s, vis := [%s], ib := %d, inext := %d, ivis := [%s] }" % (
            kl, pt_lean(b), ", ".join("(%d, %d)" % o for o in vis), idx[b], inext, ", ".join(map(str, ivis))))
    lines.append("  cons := [\n    " + ",\n    ".join(cl) + "]")
    tl = []
    for k, ((d, pts), t) in enumerate(zip(terms, tables)):
        vals = [int(v) for v in t]
        if used_keys is not None:
            vals = [v if kk in used_keys[k] else None for kk, v in enumerate(vals)]
        tree = build_tree(vals)
        i0 = [idx[q] for q in pts]
        i1 = [idx[add(q, d)] for q in pts]
        tl.append("{ d := %s, pts := [%s], i0 := [%s], i1 := [%s],\n      tbl := %s }" % (
            pt_lean(d), ", ".join(pt_lean(q) for q in pts), ", ".join(map(str, i0)), ", ".join(map(str, i1)),
            tree_lean(tree)))
    lines.append("  terms := [\n    " + ",\n    ".join(tl) + "]")
    lines.append(f"  c := {C}")
    lines.append(f"  den := {D}")
    return "\n".join(lines) + "\n"

def used_key_sets(W, terms, pats):
    out = []
    for d, pts in terms:
        s = set(np.unique(keys(pats, W, pts, d)).tolist()) | set(np.unique(keys(pats, W, pts, (0, 0, 0))).tolist())
        out.append(s)
    return out

# ---------------------------------------------------------------------------
# Elimination proofs (GolDensity.Elim)
# ---------------------------------------------------------------------------
NEG = -(10 ** 6)

def tree_neg(t):
    if t[0] == 'leaf':
        return ('leaf', -t[1])
    return ('node', tree_neg(t[1]), tree_neg(t[2]))

def tree_eval(t, bits):
    for b in bits:
        if t[0] == 'leaf':
            return t[1]
        t = t[2] if b else t[1]
    while t[0] != 'leaf':
        t = t[1]
    return t[1]

def factor_table(scope, tree):
    """Dense table (python list) over 2^|scope| (bit k = scope[k]) from a tree."""
    n = len(scope)
    return [tree_eval(tree, [(m >> k) & 1 for k in range(n)]) for m in range(1 << n)]

def con_scope(kind, ib, inext, ivis):
    return [ib, inext] + ivis if kind in ('life', 'lifew') else [ib] + ivis

def con_holds(kind, cur, cnt, hid, nxt):
    if kind in ('life', 'lifew'):
        return any(life_rule(cur, cnt + e) == bool(nxt) for e in range(hid + 1))
    return (not cur) or cnt <= kind[1]

class Elim:
    def __init__(self, W, cons, terms, tables, D, tree_fn=build_tree, used_keys=None):
        self.W = W
        idx = {q: k for k, q in enumerate(W)}
        self.idx = idx
        self.cons = []  # (kind, base, vis, ib, inext, ivis)
        for kind, b, vis in cons:
            ib = idx[b]
            inext = idx.get(add(b, (0, 0, 1)), 0) if kind == 'life' else 0
            ivis = [idx[add(b, (o[0], o[1], 0))] for o in vis]
            self.cons.append((kind, b, vis, ib, inext, ivis))
        self.term_trees = []
        for k, ((d, pts), t) in enumerate(zip(terms, tables)):
            vals = [int(v) for v in t]
            if used_keys is not None:
                vals = [v if kk in used_keys[k] else None for kk, v in enumerate(vals)]
            self.term_trees.append(tree_fn(vals))
        self.terms = terms
        self.D = D
        # initial factors: (scope list, tree)
        init = [([idx[(0, 0, 0)]], ('node', ('leaf', 0), ('leaf', D)))]
        for (d, pts), tr in zip(terms, self.term_trees):
            i0 = [idx[q] for q in pts]
            i1 = [idx[add(q, d)] for q in pts]
            init.append((i1, tr))
            init.append((i0, tree_neg(tr)))
        self.init = init

    def run(self, order=None, verbose=False):
        # active factors: id -> (scope, tree, dense table dict)
        facs = {}
        nid = 0
        for sc, tr in self.init:
            facs[nid] = (sc, tr, factor_table(sc, tr)); nid += 1
        active = set(facs)
        unused_cons = set(range(len(self.cons)))
        steps = []
        n = len(self.W)
        remaining = set(range(n))
        maxU = 0
        while remaining:
            # choose variable minimising |U|
            best = None
            for x in remaining:
                S = [f for f in active if x in facs[f][0]]
                Cs = [c for c in unused_cons if x in con_scope(*self._ck(c))]
                U = set()
                for f in S: U |= set(facs[f][0])
                for c in Cs: U |= set(con_scope(*self._ck(c)))
                U.add(x)
                key = (len(U), len(S))
                if best is None or key < best[0]:
                    best = (key, x, S, Cs, sorted(U))
            _, x, S, Cs, U = best
            if order is not None:
                pass
            remaining.discard(x)
            if not S and not Cs:
                continue
            maxU = max(maxU, len(U))
            pos = {g: k for k, g in enumerate(U)}
            outscope = [g for g in U if g != x]
            nU = len(U)
            # evaluate all assignments of U
            out = {}
            for m in range(1 << nU):
                b = lambda g: (m >> pos[g]) & 1
                ok = True
                for c in Cs:
                    kind, base, vis, ib, inext, ivis = self.cons[c]
                    cnt = sum(b(i) for i in ivis)
                    if not con_holds(kind, b(ib), cnt, 8 - len(vis), b(inext) if kind == 'life' else 0):
                        ok = False; break
                key = sum(b(g) << k for k, g in enumerate(outscope))
                if not ok:
                    out.setdefault(key, NEG)
                    continue
                v = 0
                for f in S:
                    sc, tr, tb = facs[f]
                    v += tb[sum(b(g) << k for k, g in enumerate(sc))]
                if out.get(key, NEG) < v:
                    out[key] = v
            table = [out.get(k, NEG) for k in range(1 << len(outscope))]
            tree = build_tree(table)
            facs[nid] = (outscope, tree, factor_table(outscope, tree))
            steps.append(dict(U=U, cs=sorted(Cs), kids=sorted(S), out=nid))
            active -= set(S)
            active.add(nid)
            nid += 1
            unused_cons -= set(Cs)
        roots = sorted(active)
        total = sum(max(facs[f][2]) for f in roots)
        self.facs, self.steps, self.roots = facs, steps, roots
        if verbose:
            print(f"elimination: {len(steps)} steps, max |U| = {maxU}, root bound = {total}", flush=True)
        return total, maxU

    def _ck(self, c):
        kind, base, vis, ib, inext, ivis = self.cons[c]
        return kind, ib, inext, ivis

    def emit(self, name, C, doc=""):
        lines = []
        W = self.W
        for k, (kind, b, vis, ib, inext, ivis) in enumerate(self.cons):
            kl = ".life" if kind == 'life' else f"(.deg {kind[1]})"
            lines.append("def %s_con%d : LCon := { kind := %s, base := %s, vis := [%s], ib := %d, inext := %d, ivis := [%s] }" % (
                name, k, kl, pt_lean(b), ", ".join("(%d, %d)" % o for o in vis), ib, inext, ", ".join(map(str, ivis))))
        lines.append("")
        lines.append(f"/-- {doc} -/")
        lines.append(f"def {name}Base : Cert where")
        lines.append("  W := [" + ", ".join(pt_lean(q) for q in W) + "]")
        lines.append(f"  iorig := {self.idx[(0, 0, 0)]}")
        lines.append("  cons := [" + ", ".join(f"{name}_con{k}" for k in range(len(self.cons))) + "]")
        tl = []
        for (d, pts), tr in zip(self.terms, self.term_trees):
            i0 = [self.idx[q] for q in pts]
            i1 = [self.idx[add(q, d)] for q in pts]
            tl.append("{ d := %s, pts := [%s], i0 := [%s], i1 := [%s],\n      tbl := %s }" % (
                pt_lean(d), ", ".join(pt_lean(q) for q in pts), ", ".join(map(str, i0)), ", ".join(map(str, i1)),
                tree_lean(tr)))
        lines.append("  terms := [\n    " + ",\n    ".join(tl) + "]")
        lines.append(f"  c := {C}")
        lines.append(f"  den := {self.D}")
        lines.append("")
        for f, (sc, tr, _) in self.facs.items():
            if f < len(self.init):
                lines.append(f"def {name}_f{f} : Factor := ⟨[{', '.join(map(str, sc))}], {tree_lean(tr)}⟩")
        for f, (sc, tr, _) in self.facs.items():
            if f >= len(self.init):
                lines.append(f"def {name}_f{f} : Factor := ⟨[{', '.join(map(str, sc))}], {tree_lean(tr)}⟩")
        lines.append("")
        sl = []
        for s in self.steps:
            sl.append("{ U := [%s], cs := [%s], kids := [%s], out := %s }" % (
                ", ".join(map(str, s['U'])), ", ".join(f"{name}_con{c}" for c in s['cs']),
                ", ".join(f"{name}_f{f}" for f in s['kids']), f"{name}_f{s['out']}"))
        lines.append(f"def {name} : ECert where")
        lines.append(f"  base := {name}Base")
        lines.append("  steps := [\n    " + ",\n    ".join(sl) + "]")
        lines.append("  roots := [" + ", ".join(f"{name}_f{f}" for f in self.roots) + "]")
        return "\n".join(lines) + "\n"

# ---------------------------------------------------------------------------
# DFS certificates (GolDensity.DFS)
# ---------------------------------------------------------------------------
PEN = -(10 ** 12)

def emit_dcert(name, W, cons, terms, term_trees, C, D, doc=""):
    """W must be sorted lexicographically by (t, j, i); pts likewise."""
    idx = {q: k for k, q in enumerate(W)}
    assert W == sorted(W, key=lambda q: (q[2], q[1], q[0]))
    lines = []
    conl = []
    pen = []
    for k, (kind, b, vis) in enumerate(cons):
        ib = idx[b]
        inext = idx[add(b, (0, 0, 1))] if kind == 'life' else (idx[add(b, (0, 0, -1))] if kind == 'lifew' else 0)
        ivis = [idx[add(b, (o[0], o[1], 0))] for o in vis]
        kl = ".life" if kind == 'life' else (".lifeBack" if kind == 'lifew' else f"(.deg {kind[1]})")
        lines.append("def %s_con%d : LCon := { kind := %s, base := %s, vis := [%s], ib := %d, inext := %d, ivis := [%s] }" % (
            name, k, kl, pt_lean(b), ", ".join("(%d, %d)" % o for o in vis), ib, inext, ", ".join(map(str, ivis))))
        scope = sorted(set(con_scope(kind, ib, inext, ivis)))
        pos = {g: n for n, g in enumerate(scope)}
        vals = []
        for m in range(1 << len(scope)):
            bt = lambda g: (m >> pos[g]) & 1
            ok = con_holds(kind, bt(ib), sum(bt(i) for i in ivis), 8 - len(vis), bt(inext) if kind in ('life', 'lifew') else 0)
            vals.append(0 if ok else PEN)
        pen.append((k, scope, build_tree(vals)))
    lines.append("")
    lines.append(f"/-- {doc} -/")
    lines.append(f"def {name}Base : Cert where")
    lines.append("  W := [" + ", ".join(pt_lean(q) for q in W) + "]")
    lines.append(f"  iorig := {idx[(0, 0, 0)]}")
    lines.append("  cons := [" + ", ".join(f"{name}_con{k}" for k in range(len(cons))) + "]")
    tl = []
    for (d, pts), tr in zip(terms, term_trees):
        i0 = [idx[q] for q in pts]
        i1 = [idx[add(q, d)] for q in pts]
        assert i0 == sorted(i0) and i1 == sorted(i1)
        tl.append("{ d := %s, pts := [%s], i0 := [%s], i1 := [%s],\n      tbl := %s }" % (
            pt_lean(d), ", ".join(pt_lean(q) for q in pts), ", ".join(map(str, i0)), ", ".join(map(str, i1)),
            tree_lean(tr)))
    lines.append("  terms := [\n    " + ",\n    ".join(tl) + "]")
    lines.append(f"  c := {C}")
    lines.append(f"  den := {D}")
    lines.append("")
    sl = []
    for k, scope, tr in pen:
        sl.append("{ U := [%s], cs := [%s_con%d], kids := [], out := ⟨[%s], %s⟩ }" % (
            ", ".join(map(str, scope)), name, k, ", ".join(map(str, scope)), tree_lean(tr)))
    lines.append(f"def {name} : DCert where")
    lines.append(f"  base := {name}Base")
    lines.append("  pen := [\n    " + ",\n    ".join(sl) + "]")
    return "\n".join(lines) + "\n"

def solve_lp_ipm(W, cons, terms, value_pt=(0, 0, 0), bound=30.0, verbose=True):
    """Same LP as solve_lp, with HiGHS IPM (no crossover) via highspy."""
    import highspy
    t0 = time.time()
    pats = admissible_patterns(W, cons)
    idx = {q: k for k, q in enumerate(W)}
    N = len(pats)
    offs, nv = [], 1
    for d, pts in terms:
        offs.append(nv); nv += 1 << len(pts)
    r = np.arange(N)
    rows = [r]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
    for (d, pts), o in zip(terms, offs):
        rows += [r, r]; cols += [o + keys(pats, W, pts, d), o + keys(pats, W, pts, (0, 0, 0))]
        vals += [np.ones(N), -np.ones(N)]
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv))
    A.sum_duplicates(); A.eliminate_zeros()
    val = ((pats >> idx[value_pt]) & 1).astype(float)
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf
    lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = N
    cost = np.zeros(nv); cost[0] = 1
    lo = np.full(nv, -float(bound)); hi = np.full(nv, float(bound)); lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32); lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h.passModel(lp); h.run()
    x = np.array(h.getSolution().col_value)
    if verbose:
        print(f"|W|={len(W)} patterns={N} vars={nv} LP c={x[0]:.9f} ({time.time()-t0:.1f}s)", flush=True)
    return x, pats, offs, A, val

def emit_dfs_split(name, n, r, files, modbase, datamod):
    """Prefix lemmas `name_p<k>` for k < 2^r, split over `files` modules.
    Prefix bits v0..v_{r-1}; k = sum v_i 2^(r-1-i) (v0 most significant)."""
    out = []
    per = (1 << r) // files
    for f in range(files):
        lines = [f"import {datamod}", "", "set_option maxRecDepth 100000", "",
                 f"/-! Kernel-checked DFS prefix lemmas {f * per}–{(f + 1) * per - 1} for `{name}` (generated). -/", ""]
        for k in range(f * per, (f + 1) * per):
            bits = [(k >> (r - 1 - i)) & 1 for i in range(r)]
            lst = ", ".join("true" if v else "false" for v in bits)
            lines.append("set_option maxHeartbeats 0 in")
            lines.append(f"theorem {name}_p{k} : dfs {name}.base.c {n - r} {r} (applyPrefix 0 [{lst}] {name}.factors) = true := by")
            lines.append("  decide +kernel")
            lines.append("")
        out.append((f"{modbase}{f}", "\n".join(lines)))
    return out

def emit_dfs_combine(name, n, r):
    pat = "_"
    for i in reversed(range(r)):
        pat = f"_ | ⟨v{i}, {pat}⟩"
    # innermost: after v_{r-1}, the tail must be [] : pattern  _ | ⟨_, _⟩
    pat = "_"
    inner = "_ | ⟨_, _⟩"
    for i in reversed(range(r)):
        inner = f"_ | ⟨v{i}, {inner}⟩"
    lines = [f"theorem {name}_dfs : dfs {name}.base.c {name}.base.W.length 0 {name}.factors = true := by",
             f"  show dfs {name}.base.c ({n - r} + {r}) 0 {name}.factors = true",
             f"  refine dfs_of_prefixes _ {n - r} {r} 0 _ (fun l hl => ?_)",
             f"  rcases l with {inner} <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega",
             "  " + " <;> ".join(f"cases v{i}" for i in range(r)),
             "  exacts [" + ", ".join(f"{name}_p{k}" for k in range(1 << r)) + "]"]
    return "\n".join(lines) + "\n"


def exact_reconstruct(A, val, x, cstar, tol=1e-6, DEN=10 ** 7):
    """Exact rational optimal solution with value cstar from an interior solution x of
    min c s.t. A[:, 0] * c + A[:, 1:] h + val <= 0 (A[:, 0] = -1).  Returns (h list of Fractions, L)."""
    import flint, math
    A = A.tocsr()
    N, nv = A.shape
    slack = -(A @ x + val)
    T = np.nonzero(slack < tol)[0]
    At = A[T][:, 1:].toarray().astype(np.int64)
    p = 2 ** 31 - 1
    R = flint.nmod_mat(At.shape[0], At.shape[1], [int(v) % p for v in At.ravel()], p).rref()[0]
    piv = []
    for i in range(R.nrows()):
        for j in range(R.ncols()):
            if int(R[i, j]) != 0:
                piv.append(j); break
    piv = np.array(piv, dtype=np.int64)
    RT = flint.nmod_mat(len(piv), At.shape[0], [int(v) % p for v in At[:, piv].T.ravel()], p).rref()[0]
    prow = []
    for i in range(RT.nrows()):
        for j in range(RT.ncols()):
            if int(RT[i, j]) != 0:
                prow.append(j); break
    prow = np.array(prow, dtype=np.int64)
    free = np.setdiff1d(np.arange(nv - 1), piv)
    h = [None] * (nv - 1)
    for j in free:
        h[j] = F(int(round(x[1 + j] * DEN)), DEN)
    hf = [h[j] for j in free]
    B = At[np.ix_(prow, piv)]; Af = At[np.ix_(prow, free)]
    rhs = []
    for k, ri in enumerate(prow):
        sacc = cstar - int(val[T[ri]])
        nz = np.nonzero(Af[k])[0]
        sacc -= sum(int(Af[k][t]) * hf[t] for t in nz)
        rhs.append(sacc)
    if len(piv):
        sol = flint.fmpq_mat(len(prow), len(piv), [int(v) for v in B.ravel()]).solve(
            flint.fmpq_mat(len(prow), 1, [flint.fmpq(r.numerator, r.denominator) for r in rhs]))
        for k, j in enumerate(piv):
            q = sol[k, 0]; h[j] = F(int(q.p), int(q.q))
    L = 1
    for v in h:
        L = L * v.denominator // math.gcd(L, v.denominator)
    hint = [int(v * L) for v in h]
    worst = None
    for r_ in range(N):
        s0, e0 = A.indptr[r_], A.indptr[r_ + 1]
        tot = sum(int(A.data[t]) * hint[A.indices[t] - 1] for t in range(s0, e0) if A.indices[t] != 0) + int(val[r_]) * L
        worst = tot if worst is None or tot > worst else worst
    return h, L, F(worst, L), len(T)

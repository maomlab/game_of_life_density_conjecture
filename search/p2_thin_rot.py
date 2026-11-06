"""V1 (ROADMAP, impossibility plan): the thin-window LP with the 90-degree rotation coupled in.

A maximizing invariant measure can be averaged over the 8 symmetries of the square and the phase
exchange without changing its density, so its 3x3 marginal is invariant under the rotation by 90
degrees.  The thin LP (p2_thin_support.py) uses only the symmetries of the 3 x k shape (left-right
mirror, up-down flip, phase exchange); vertical structures are seen 3 columns at a time while
horizontal ones are checked along their length.  ROT=1 adds the rotation as a constraint on the
3x3 marginal at every vertical position.  In the certificate this is a term F(s) summed over the
k - 2 sub-windows s of a word, where F is constant on the orbits of the shape group and sums to
zero over every orbit of the full group: one free variable z per full orbit that splits into two
shape orbits (F = z on the orbit with the smaller code, -z on the other).
Words: every admissible 3x3 window (ALLOWED=0) or only the A2-allowed ones (ALLOWED=1).
LAMBDA=x subtracts x * (glue frequency of the word's 3x3 sub-windows, glue = outside A2) from the
density (GLUE=1191: outside the 1 191 genuine windows instead); LAMBDA=thresh bisects for the smallest x with value <= 1/2 (the glue credit lambda*);
LAMBDA=newton finds it by Dinkelbach steps x = (density - 1/2) / glue of the optimal pseudo-measure.
CLASSES=file.json restricts the 3x3 windows to the listed classes (a restricted LP: a lower bound on
the unrestricted value); SUPPORT=1 prints the optimum's support classes, SUPPORT_OUT=file.json saves them.
usage: [ROT=1] [ALLOWED=0] [SOLVER=ipm|pdlp] [LAMBDA=x|thresh|newton] python3 p2_thin_rot.py K [K ...]   (run from search/)"""
import os
import sys
import time
import numpy as np
import scipy.sparse as sp
import highspy
from p2_family_core import tables
from p2_glue_vocab import canon_table
from p2_thin_colgen import row_codes, words_of, lp_keys
from p2_thin_support import orbit_reps, canon_keys


def code_map(f):
    """Image of every 18-bit pair-window code (bit t*9 + 3j + i) under the cell map f(i, j, t)."""
    codes = np.arange(1 << 18)
    out = np.zeros_like(codes)
    for t in (0, 1):
        for j in range(3):
            for i in range(3):
                i2, j2, t2 = f(i, j, t)
                out |= ((codes >> (t * 9 + 3 * j + i)) & 1) << (t2 * 9 + 3 * j2 + i2)
    return out


def rotation_split():
    """Per code: the coupling variable (or -1) and its sign."""
    mir = code_map(lambda i, j, t: (2 - i, j, t))
    flp = code_map(lambda i, j, t: (i, 2 - j, t))
    pha = code_map(lambda i, j, t: (i, j, 1 - t))
    codes = np.arange(1 << 18)
    g = codes.copy()
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                x = codes
                if a:
                    x = mir[x]
                if b:
                    x = flp[x]
                if c:
                    x = pha[x]
                g = np.minimum(g, x)
    full = canon_table()
    gmin = np.full(1 << 18, 1 << 18, dtype=np.int64)
    gmax = np.full(1 << 18, -1, dtype=np.int64)
    np.minimum.at(gmin, full, g)
    np.maximum.at(gmax, full, g)
    split = gmin[full] != gmax[full]                 # the full orbit has two shape orbits
    ids = -np.ones(1 << 18, dtype=np.int64)
    reps = np.unique(full[split])
    ids[reps] = np.arange(len(reps))
    var = np.where(split, ids[full], -1)
    sign = np.where(split, np.where(g == gmin[full], 1, -1), 0)
    return var, sign


def solve(k, rot, allowed, lam=0.0, quiet=False):
    W3, ok, adm = tables()
    good3 = adm.copy()
    ok2 = ok.copy()
    ok2[np.load('logs/p2_allowed_A2_extra.npy')] = True
    if allowed:
        good3 &= ok2
    if os.environ.get('CLASSES'):
        import json
        keep = np.array(json.load(open(os.environ['CLASSES'])))
        good3 &= np.isin(canon_table(), keep)
    code = row_codes()
    t0 = time.time()
    words, nall = orbit_reps(good3[code], k)
    N = len(words)
    oj = k // 2
    val = 0.5 * (((words[:, oj] >> 1) & 1) + ((words[:, oj] >> 4) & 1)).astype(float)
    if k % 2 == 0:
        val = 0.5 * val + 0.25 * (((words[:, oj - 1] >> 1) & 1) + ((words[:, oj - 1] >> 4) & 1))
    gl = None
    if lam:
        gl = np.zeros(N)
        ref = ok if os.environ.get('GLUE') == '1191' else ok2
        for j in range(k - 2):
            gl += ~ref[code[words[:, j], words[:, j + 1], words[:, j + 2]]]
        val0 = val.copy()
        val = val - lam * gl / (k - 2)
    L, R, T, B = lp_keys(words)
    uH, invH = np.unique(np.r_[L, R], return_inverse=True)
    uV, invV = np.unique(np.r_[T, B], return_inverse=True)
    del L, R, T, B
    cH, sH = canon_keys(uH, k, 4, k, 0)
    cV, sV = canon_keys(uV, k - 1, 6, k, 2)
    oH, colH = np.unique(cH, return_inverse=True)
    oV, colV = np.unique(cV, return_inverse=True)
    nH, nV = len(oH), len(oV)
    sgnH, colH = sH[invH], colH[invH]
    sgnV, colV = sV[invV], colV[invV]
    r = np.arange(N)
    rows = [r] * 5
    cols = [np.zeros(N, dtype=np.int64), 1 + colH[:N], 1 + colH[N:], 1 + nH + colV[:N], 1 + nH + colV[N:]]
    vals = [-np.ones(N), -sgnH[:N], sgnH[N:], sgnV[:N], -sgnV[N:]]
    nZ = 0
    if rot:
        var, sign = rotation_split()
        used = np.unique(np.concatenate([var[code[words[:, j], words[:, j + 1], words[:, j + 2]]]
                                         for j in range(k - 2)]))
        used = used[used >= 0]
        zcol = -np.ones(var.max() + 1, dtype=np.int64)
        zcol[used] = np.arange(len(used))
        nZ = len(used)
        for j in range(k - 2):
            s = code[words[:, j], words[:, j + 1], words[:, j + 2]]
            m = var[s] >= 0
            rows.append(r[m])
            cols.append(1 + nH + nV + zcol[var[s[m]]])
            vals.append(sign[s[m]].astype(float))
    nv = 1 + nH + nV + nZ
    A = sp.csc_matrix((np.concatenate(vals).astype(float), (np.concatenate(rows), np.concatenate(cols))),
                      shape=(N, nv))
    A.sum_duplicates()
    A.eliminate_zeros()
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", os.environ.get('SOLVER', 'ipm'))
    h.setOptionValue("run_crossover", "off")
    h.setOptionValue("ipm_optimality_tolerance", 1e-10)
    inf = highspy.kHighsInf
    Lp = highspy.HighsLp()
    Lp.num_col_, Lp.num_row_ = nv, N
    c = np.zeros(nv); c[0] = 1
    Lp.col_cost_, Lp.col_lower_, Lp.col_upper_ = c, np.full(nv, -inf), np.full(nv, inf)
    Lp.row_lower_, Lp.row_upper_ = np.full(N, -inf), -val
    Lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    Lp.a_matrix_.start_, Lp.a_matrix_.index_ = A.indptr.astype(np.int32), A.indices.astype(np.int32)
    Lp.a_matrix_.value_ = A.data
    t1 = time.time()
    h.passModel(Lp)
    h.run()
    x = np.array(h.getSolution().col_value)
    if os.environ.get('SUPPORT') and not quiet:
        mu = -np.array(h.getSolution().row_dual)
        canon = canon_table()
        a1 = set(canon[np.load('logs/p2_allowed_A1_extra.npy')].tolist())
        a2 = set(canon[np.load('logs/p2_allowed_A2_extra.npy')].tolist()) - a1
        mass = {}
        for j in range(k - 2):
            cl = canon[code[words[:, j], words[:, j + 1], words[:, j + 2]]]
            for c, m in zip(cl, mu):
                if m > 1e-9:
                    mass[c] = mass.get(c, 0) + m / (k - 2)
        tot = sum(mass.values())
        top = sorted(mass.items(), key=lambda t: -t[1])
        ex1 = sum(m for c, m in mass.items() if c in a1) / tot
        ex2 = sum(m for c, m in mass.items() if c in a2) / tot
        print(f"  support: {len(top)} classes; mass on the 31 A1 classes {ex1:.3f}, on the 5 A2 classes {ex2:.3f}")
        print("  top:", ", ".join(f"{c:#07x}{'+' if c in a1 else '^' if c in a2 else ''} {m / tot:.3f}" for c, m in top[:20]))
        if os.environ.get('SUPPORT_OUT'):
            import json
            json.dump(sorted(int(c) for c in mass), open(os.environ['SUPPORT_OUT'], 'w'))
    if quiet == 'stats':
        mu = -np.array(h.getSolution().row_dual)
        mu = mu / mu.sum()
        return x[0], float(mu @ val0), float(mu @ gl) / (k - 2)
    if quiet:
        return x[0]
    print(f"3x{k}{' A2-allowed' if allowed else ''}{' + rotation' if rot else ''}"
          f"{f' - {lam:g} glue' if lam else ''}: {nall} words, {N} orbit rows, "
          f"{nv} variables ({nZ} rotation); value {x[0]:.6f} "
          f"({h.modelStatusToString(h.getModelStatus())}; setup {t1 - t0:.0f}s, LP {time.time() - t1:.0f}s)",
          flush=True)
    return x[0]


def main():
    rot = os.environ.get('ROT', '1') == '1'
    allowed = os.environ.get('ALLOWED', '0') == '1'
    lam = os.environ.get('LAMBDA', '0')
    for k in map(int, sys.argv[1:]):
        if lam == 'newton':
            x = 1e-9
            for it in range(12):
                v, d, g = solve(k, rot, allowed, x, quiet='stats')
                print(f"  lambda = {x:.6f}: value {v:.6f}, optimum density {d:.6f}, glue {g:.6f}", flush=True)
                if v <= 0.5 + 1e-8 or g <= 0:
                    break
                x = max(x, (d - 0.5) / g)
            print(f"3x{k}{' + rotation' if rot else ''}: glue credit lambda* = {x:.6f} (Dinkelbach)", flush=True)
            continue
        if lam != 'thresh':
            solve(k, rot, allowed, float(lam))
            continue
        lo, hi = 0.0, 1.0
        while hi - lo > 1e-5:
            mid = (lo + hi) / 2
            if solve(k, rot, allowed, mid, quiet=True) <= 0.5 + 1e-9:
                hi = mid
            else:
                lo = mid
        print(f"3x{k}{' + rotation' if rot else ''}: glue credit lambda* = {hi:.5f} "
              f"(density <= 1/2 + lambda* x glue frequency, glue = outside {'the 1191 set' if os.environ.get('GLUE') == '1191' else 'A2'})", flush=True)


if __name__ == '__main__':
    main()

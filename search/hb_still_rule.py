"""A local flow rule proving HB for still lifes? (ROADMAP, track B step 0, 2026-11-26.)

HB for still lifes: #live(Q) - #dead(Q) <= 1/2 * (orthogonal edges leaving Q).  A local rule assigns
to each orthogonal edge a flow f in [-c, c] that depends only on the 3 x 4 block of cells around the
edge (the same function for vertical edges, by transposition), such that at every cell the net
outflow is >= 1 if the cell is live and in [-1, 0] if it is dead.  Summing over Q gives HB with
constant c.  The four edges at a cell see the 21-cell plus around it, so the rule must work on every
21-cell plus that is consistent with a still life (each cell: live with <= 3 visible live
neighbours and >= 2 possible, dead not with exactly 3 when all neighbours are visible).
This LP minimizes c over all such rules.  c = 1/2 would prove HB for still lifes (after an exact
check); c > 1/2 says the context or the consistency test must grow.
usage (from search/): python3 hb_still_rule.py"""
import time
import numpy as np
import scipy.sparse as sp
import highspy

PLUS = [(r, c) for r in (-1, 0, 1) for c in range(-2, 3)] + [(r, c) for r in (-2, 2) for c in (-1, 0, 1)]
PI = {p: i for i, p in enumerate(PLUS)}
OFFH = [(dr, dc) for dr in (-1, 0, 1) for dc in (-1, 0, 1, 2)]          # around edge (0,0)->(0,1)
NB = [(dr, dc) for dr in (-1, 0, 1) for dc in (-1, 0, 1) if dr or dc]


def main():
    t0 = time.time()
    codes = np.arange(1 << 21, dtype=np.int64)
    bit = lambda p: (codes >> PI[p]) & 1                                   # noqa: E731
    good = np.ones(len(codes), dtype=bool)
    for p in PLUS:
        nbs = [(p[0] + a, p[1] + b) for a, b in NB if (p[0] + a, p[1] + b) in PI]
        hid = 8 - len(nbs)
        cnt = sum(bit(q) for q in nbs)
        live = bit(p) == 1
        good &= np.where(live, (cnt <= 3) & (cnt + hid >= 2), ~((cnt == 3) & (hid == 0)))
    codes = codes[good]
    print(f"{len(codes)} consistent plus patches ({time.time() - t0:.0f}s)", flush=True)
    bit = lambda p: (codes >> PI[p]) & 1                                   # noqa: E731

    def ctxH(r, c):          # context of the edge (r,c)->(r,c+1)
        out = np.zeros(len(codes), dtype=np.int64)
        for i, (dr, dc) in enumerate(OFFH):
            out |= bit((r + dr, c + dc)) << i
        return out

    def ctxV(r, c):          # edge (r,c)->(r+1,c): the transposed H context
        out = np.zeros(len(codes), dtype=np.int64)
        for i, (dr, dc) in enumerate(OFFH):
            out |= bit((r + dc, c + dr)) << i
        return out

    rows = np.stack([bit((0, 0)), ctxH(0, 0), ctxV(0, 0), ctxH(0, -1), ctxV(-1, 0)], axis=1)
    rows = np.unique(rows, axis=0)
    keys = np.unique(rows[:, 1:].ravel())
    ki = {int(k): i for i, k in enumerate(keys)}
    nv = len(keys)
    print(f"{len(rows)} distinct constraints, {nv} edge contexts ({time.time() - t0:.0f}s)", flush=True)
    R, C, V, lo, up = [], [], [], [], []
    inf = highspy.kHighsInf
    for r, (live, h0, v0, hl, vu) in enumerate(rows):
        coef = {}
        for k, s in ((h0, 1), (v0, 1), (hl, -1), (vu, -1)):
            coef[ki[int(k)]] = coef.get(ki[int(k)], 0) + s
        for j, s in coef.items():
            if s:
                R.append(r); C.append(j); V.append(s)
        lo.append(1 if live else -1); up.append(inf if live else 0)
    r = len(rows)
    for j in range(nv):
        R += [r, r, r + 1, r + 1]; C += [j, nv, j, nv]; V += [1, -1, -1, -1]
        lo += [-inf, -inf]; up += [0, 0]; r += 2
    M = sp.csc_matrix((np.array(V, float), (R, C)), shape=(r, nv + 1))
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    lp = highspy.HighsLp()
    lp.num_col_, lp.num_row_ = nv + 1, r
    cost = np.zeros(nv + 1); cost[-1] = 1
    lp.col_cost_, lp.col_lower_, lp.col_upper_ = cost, np.full(nv + 1, -inf), np.full(nv + 1, inf)
    lp.row_lower_, lp.row_upper_ = np.array(lo, float), np.array(up, float)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = M.indptr.astype(np.int32)
    lp.a_matrix_.index_ = M.indices.astype(np.int32)
    lp.a_matrix_.value_ = M.data
    h.passModel(lp)
    h.run()
    st = h.modelStatusToString(h.getModelStatus())
    val = h.getInfo().objective_function_value
    print(f"least edge capacity of a 3x4-context rule on all consistent plus patches: {val:.6f} ({st}, {time.time() - t0:.0f}s)", flush=True)
    return val, np.array(h.getSolution().col_value)[:nv], keys




def exact_check(den_try=(4, 8, 12, 16, 24, 48)):
    """Round the LP rule to a common denominator and re-check every constraint in integers."""
    val, f, keys = main()
    codes = np.arange(1 << 21, dtype=np.int64)
    bit = lambda p: (codes >> PI[p]) & 1                                   # noqa: E731
    good = np.ones(len(codes), dtype=bool)
    for p in PLUS:
        nbs = [(p[0] + a, p[1] + b) for a, b in NB if (p[0] + a, p[1] + b) in PI]
        hid = 8 - len(nbs)
        cnt = sum(bit(q) for q in nbs)
        live = bit(p) == 1
        good &= np.where(live, (cnt <= 3) & (cnt + hid >= 2), ~((cnt == 3) & (hid == 0)))
    codes = codes[good]
    bit = lambda p: (codes >> PI[p]) & 1                                   # noqa: E731

    def ctx(r, c, transpose):
        out = np.zeros(len(codes), dtype=np.int64)
        for i, (dr, dc) in enumerate(OFFH):
            out |= bit((r + dc, c + dr) if transpose else (r + dr, c + dc)) << i
        return out

    idx = lambda k: np.searchsorted(keys, k)                               # noqa: E731
    h0, v0, hl, vu = idx(ctx(0, 0, False)), idx(ctx(0, 0, True)), idx(ctx(0, -1, False)), idx(ctx(-1, 0, True))
    live = bit((0, 0)) == 1
    for den in den_try:
        F = np.rint(f * den).astype(np.int64)
        if np.abs(F).max() * 2 > den:
            continue
        net = F[h0] + F[v0] - F[hl] - F[vu]
        ok = np.where(live, net >= den, (net >= -den) & (net <= 0))
        print(f"denominator {den}: |f| <= {np.abs(F).max()}/{den}; all {len(codes)} patches satisfied: {bool(ok.all())}"
              f" ({int((~ok).sum())} violations)", flush=True)
        if ok.all():
            np.savez("logs/hb_still_rule.npz", keys=keys, F=F, den=den)
            return den, F, keys
    return None


if __name__ == '__main__':
    exact_check()

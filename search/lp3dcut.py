"""Local LP relaxation for space-time Life orbits on a window [0,a) x [0,b) x [0,T),
solved in dual form by cutting planes (highspy, warm-started dual simplex).

Dual: minimise c subject to, for every admissible pattern P on the window,
   P(origin) + sum_{i=x,y,t} h_i(P|W_i + e_i) - h_i(P|W_i) <= c,
where W_i = window minus its last slab in direction i.  Admissible: every exact B3/S23
constraint inside the window, plus (if partial) every valid partial-neighbourhood implication."""
import sys, time, argparse
import numpy as np
import highspy

def life_ok_next(cur, cnt, hid):
    """set of allowed next values given cur state, visible live count, hidden count"""
    s = set()
    for e in range(hid + 1):
        c = cnt + e
        s.add(1 if (c == 3 or (cur and c == 2)) else 0)
    return s

def enum_window(a, b, T, partial=True):
    A = a * b
    cells = [(i, j) for j in range(b) for i in range(a)]
    nbrs = []
    for (i, j) in cells:
        vis = [(i + di) + (j + dj) * a for di in (-1, 0, 1) for dj in (-1, 0, 1)
               if (di, dj) != (0, 0) and 0 <= i + di < a and 0 <= j + dj < b]
        nbrs.append((vis, 8 - len(vis)))
    L = np.arange(1 << A, dtype=np.int64)
    # forced / free masks for the next layer, per layer pattern
    forced_val = np.zeros(1 << A, dtype=np.int64)
    free_mask = np.zeros(1 << A, dtype=np.int64)
    dead = np.zeros(1 << A, dtype=bool)  # impossible (never happens: some value always allowed)
    for k, (vis, hid) in enumerate(nbrs):
        cnt = np.zeros(1 << A, dtype=np.int64)
        for v in vis:
            cnt += (L >> v) & 1
        cur = (L >> k) & 1
        if hid > 0 and not partial:
            free_mask |= 1 << k
            continue
        can1 = np.zeros(1 << A, dtype=bool); can0 = np.zeros(1 << A, dtype=bool)
        for e in range(hid + 1):
            c = cnt + e
            nxt = np.where(cur == 1, (c == 2) | (c == 3), c == 3)
            can1 |= nxt; can0 |= ~nxt
        forced_val |= np.where(can1 & ~can0, 1 << k, 0)
        free_mask |= np.where(can1 & can0, 1 << k, 0)
    # enumerate
    pats = L.copy()
    last = L.copy()
    for s in range(1, T):
        fm = free_mask[last]; fv = forced_val[last]
        nfree = np.array([bin(int(m)).count('1') for m in range(1)], dtype=np.int64)  # placeholder
        cnts = np.vectorize(lambda m: bin(int(m)).count('1'))(fm) if len(fm) < 10 ** 6 else None
        if cnts is None:
            cnts = np.zeros(len(fm), dtype=np.int64)
            x = fm.copy()
            while x.any():
                cnts += x & 1; x >>= 1
        total = int((1 << cnts).sum())
        newp = np.empty(total, dtype=np.int64); newl = np.empty(total, dtype=np.int64)
        pos = 0
        # group by number of free cells for vectorised subset deposit
        for nf in np.unique(cnts):
            sel = np.nonzero(cnts == nf)[0]
            m = len(sel)
            sub = np.arange(1 << nf, dtype=np.int64)
            # bit positions of free cells per selected pattern
            fms = fm[sel]
            bitpos = np.zeros((m, max(nf, 1)), dtype=np.int64)
            x = fms.copy(); kk = np.zeros(m, dtype=np.int64)
            for bitk in range(A):
                has = ((x >> bitk) & 1).astype(bool)
                rows = np.nonzero(has)[0]
                bitpos[rows, kk[rows]] = bitk
                kk[rows] += 1
            dep = np.zeros((m, 1 << nf), dtype=np.int64)
            for t in range(nf):
                dep |= ((sub[None, :] >> t) & 1) << bitpos[:, t:t + 1]
            layer = fv[sel][:, None] | dep
            cnt_ = m * (1 << nf)
            newl[pos:pos + cnt_] = layer.ravel()
            newp[pos:pos + cnt_] = (pats[sel][:, None] | (layer << (s * A))).ravel()
            pos += cnt_
        pats, last = newp, newl
    return pats

def gather(pats, positions):
    out = np.zeros(len(pats), dtype=np.int64)
    for k, p in enumerate(positions):
        out |= ((pats >> p) & 1) << k
    return out

def solve(a, b, T, partial=True, origin=None, bound=30.0, batch=20000, tol=1e-9, verbose=True):
    t0 = time.time()
    pats = enum_window(a, b, T, partial)
    N = len(pats)
    A = a * b
    pos = lambda i, j, s: s * A + j * a + i
    if origin is None:
        origin = (a // 2, b // 2, T // 2)
    val = ((pats >> pos(*origin)) & 1).astype(np.float64)
    dirs = []
    for (di, dj, ds) in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        Wi = [(i, j, s) for s in range(T - ds) for j in range(b - dj) for i in range(a - di)]
        k0 = gather(pats, [pos(i, j, s) for (i, j, s) in Wi])
        k1 = gather(pats, [pos(i + di, j + dj, s + ds) for (i, j, s) in Wi])
        keys, inv = np.unique(np.concatenate([k0, k1]), return_inverse=True)
        dirs.append((Wi, keys, inv[:N], inv[N:]))
    offs = [1]
    for d in dirs:
        offs.append(offs[-1] + len(d[1]))
    nv = offs[-1]
    if verbose:
        print(f"window {a}x{b}x{T} partial={partial}: {N} patterns, {nv} vars (enum {time.time()-t0:.1f}s)", flush=True)
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    inf = highspy.kHighsInf
    lo = np.full(nv, -bound); hi = np.full(nv, bound); lo[0] = -inf; hi[0] = inf
    cost = np.zeros(nv); cost[0] = 1.0
    h.addVars(nv, lo, hi)
    h.changeColsCost(nv, np.arange(nv, dtype=np.int32), cost)
    I0 = [offs[i] + dirs[i][2] for i in range(3)]
    I1 = [offs[i] + dirs[i][3] for i in range(3)]
    def rows_for(sel):
        m = len(sel)
        starts, idxs, vals = [], [], []
        for r in sel:
            coef = {0: -1.0}
            for i in range(3):
                a1 = int(I1[i][r]); a0 = int(I0[i][r])
                coef[a1] = coef.get(a1, 0.0) + 1.0
                coef[a0] = coef.get(a0, 0.0) - 1.0
            starts.append(len(idxs))
            for k, v in coef.items():
                if v != 0.0:
                    idxs.append(k); vals.append(v)
        return np.array(starts, dtype=np.int32), np.array(idxs, dtype=np.int32), np.array(vals)
    added = np.zeros(N, dtype=bool)
    rng = np.random.default_rng(0)
    sel = rng.choice(N, size=min(batch, N), replace=False)
    it = 0
    x = np.zeros(nv)
    while True:
        st, ix, vv = rows_for(sel)
        h.addRows(len(sel), np.full(len(sel), -inf), -val[sel], len(ix), st, ix, vv)
        added[sel] = True
        h.run()
        x = np.array(h.getSolution().col_value)
        c = x[0]
        viol = val - c
        for i in range(3):
            viol += x[I1[i]] - x[I0[i]]
        viol[added] = -1
        mx = viol.max()
        it += 1
        if verbose:
            print(f"  it {it}: c = {c:.9f}, rows = {added.sum()}, max viol = {mx:.2e} ({time.time()-t0:.1f}s)", flush=True)
        if mx <= tol:
            break
        cand = np.nonzero(viol > tol)[0]
        if len(cand) > batch:
            cand = cand[np.argsort(-viol[cand])[:batch]]
        sel = cand
    return c, x, dict(pats=pats, dirs=dirs, offs=offs, origin=origin, a=a, b=b, T=T)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("a", type=int); ap.add_argument("b", type=int); ap.add_argument("T", type=int)
    ap.add_argument("--nopartial", action="store_true")
    args = ap.parse_args()
    c, x, info = solve(args.a, args.b, args.T, partial=not args.nopartial)
    print(f"RESULT window {args.a}x{args.b}x{args.T} partial={not args.nopartial}: LP value {c:.9f}")

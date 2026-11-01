"""Can long-range Fourier information replace window size?  Still lifes on a window too small for
local certificates (k x l with k or l = 2: LP value 2/3, while 3 x 3 gives exactly 1/2), with the
Delsarte-type cuts of pd_delsarte.py (positive definiteness plus the sign condition, site or
domino features, L x L box).  If the cuts bring the value down toward 1/2, Fourier constraints
carry information that small windows lack; if not, at this order they are implied by local
consistency.
usage: python3 pd_delsarte_still.py k l L [rounds] [site|domino]"""
import sys
import time
import numpy as np
import scipy.sparse as sp
from pd_cuts import solve_lp
from pd_delsarte import mobius, separate

OFFS = [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]


def build(k, l, ftype):
    cells = [(i, j) for i in range(k) for j in range(l)]
    idx = {c: n for n, c in enumerate(cells)}
    n = len(cells)
    P = np.arange(1 << n, dtype=np.int64)
    bit = lambda c: (P >> idx[c]) & 1
    ok = np.ones(len(P), dtype=bool)
    for c in cells:
        vis = [(c[0] + o[0], c[1] + o[1]) for o in OFFS if (c[0] + o[0], c[1] + o[1]) in idx]
        if len(vis) < 5:
            continue
        cnt = sum(bit(v) for v in vis)
        cur = bit(c)
        good = np.zeros(len(P), dtype=bool)
        for e in range(8 - len(vis) + 1):
            m = cnt + e
            good |= np.where(cur == 1, (m == 2) | (m == 3), m != 3)
        ok &= good
    pats = P[ok]
    N = len(pats)
    fb = lambda c: ((pats >> idx[c]) & 1).astype(np.float64)
    rows, cols, vals, r0 = [], [], [], 0
    for d in [(1, 0), (0, 1)]:
        pts = [c for c in cells if (c[0] + d[0], c[1] + d[1]) in idx]
        k1 = sum(((pats >> idx[(c[0] + d[0], c[1] + d[1])]) & 1) << m for m, c in enumerate(pts))
        k0 = sum(((pats >> idx[c]) & 1) << m for m, c in enumerate(pts))
        rows += [r0 + k1, r0 + k0]; cols += [np.arange(N)] * 2
        vals += [np.ones(N), -np.ones(N)]
        r0 += 1 << len(pts)
    B = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                      shape=(r0, N))
    B.sum_duplicates(); B.eliminate_zeros()
    B = B[np.unique(B.nonzero()[0])]
    obj = fb((0, 0))
    offs = [(0, 0)] if ftype == "site" else [(0, 0), (0, 1)]
    m = 1 << len(offs)
    monos = [[offs[i] for i in range(len(offs)) if (S >> i) & 1] for S in range(m)]
    places = [u for u in cells if all((u[0] + o[0], u[1] + o[1]) in idx for o in offs)]

    def feat(S, u):
        f = np.ones(N)
        for o in S:
            f = f * fb((u[0] + o[0], u[1] + o[1]))
        return f
    known = {}
    for u in places:
        for w in places:
            known.setdefault((w[0] - u[0], w[1] - u[1]), (u, w))
    F = {v: [[feat(monos[a], u) * feat(monos[b], w) for b in range(m)] for a in range(m)]
         for v, (u, w) in known.items()}
    return N, B, obj, F, m


def main(k, l, L, rounds, ftype):
    t0 = time.time()
    N, B, obj, F, m = build(k, l, ftype)
    Cmob = mobius(int(np.log2(m)))
    print(f"still lifes, {k}x{l} window: {N} patterns, {len(F)} known offsets", flush=True)
    cuts = []
    for r in range(rounds):
        val, mu = solve_lp(N, B, obj, cuts)
        Cv = {v: np.array([[F[v][a][b] @ mu for b in range(m)] for a in range(m)]) for v in F}
        mvec = Cv[(0, 0)][0, :]
        tmin, Yt, lam, nfree = separate(Cv, mvec, L, m, Cmob)
        cutY = np.zeros(N)
        for v, Y in Yt.items():
            for a in range(m):
                for b in range(m):
                    cutY += Y[a, b] * F[v][a][b]
        cutL = sum(lam[b] * F[(0, 0)][0][b] for b in range(m))
        g1, g2 = (cutY + cutL) @ mu, (cutY - cutL) @ mu
        cut = cutY + cutL if abs(g1 - tmin) < abs(g2 - tmin) else cutY - cutL
        print(f"  round {r}: LP value {val:.6f}, completion min eigenvalue {tmin:.3e}, "
              f"dual check {cut @ mu:.3e} ({time.time() - t0:.0f}s)", flush=True)
        if tmin > -1e-7:
            break
        cuts.append(cut / max(1e-12, np.abs(cut).max()))
    print(f"still lifes {k}x{l}, {L}x{L} box, {ftype}: value {val:.6f} after {len(cuts)} cuts")


if __name__ == "__main__":
    k, l, L = map(int, sys.argv[1:4])
    rounds = int(sys.argv[4]) if len(sys.argv) > 4 else 20
    ftype = sys.argv[5] if len(sys.argv) > 5 else "site"
    main(k, l, L, rounds, ftype)

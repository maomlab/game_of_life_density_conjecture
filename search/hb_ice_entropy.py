"""Residual entropy of saturated HB orientations on density-1/2 configurations
(paper/height_functions_period2, question q:rough(b); 2026-11-29).

On a density-1/2 torus every HB orientation is saturated: in-degree 1 at stators, 2 at rotors, 3 at
dead cells.  For a configuration given as an R x C array (periodic), take the cylinder of
circumference R and infinite length obtained by repeating the C columns.  The column transfer
operator T acts on the 2^R orientations of the horizontal edges crossing a vertical cut; the number
of orientations of k periods of the cylinder grows like lambda^k, lambda = Perron root of T, and
    h(R x C) = log(lambda) / (R C)
is the entropy per cell of that cylinder.  Covers of growing circumference (m R x C, m = 1, 2, ...)
approximate the residual entropy of the configuration (the analogue of Lieb's square-ice constant
log(4/3)^(3/2) = 0.4315 for the ice rule at every vertex).

T is applied row by row (profile DP): the state is the cut, partly replaced by the outgoing edges,
together with the first and the current vertical edge of the column.  lambda by power iteration on
(I + T), which converges to the Perron root even when T is block structured (T preserves the
cut flux after a full period, so it is block diagonal by popcount).
Checks: exact counts on small tori by brute force against trace(T^k) from the DP.
usage (from search/): python3 hb_ice_entropy.py [MAXR] [MAXCELLS]
       python3 hb_ice_entropy.py lower [MAXCELLS]   (rigorous plaquette lower bounds)"""
import sys
ARGV = list(sys.argv)
import itertools
import time
from collections import defaultdict
import numpy as np

import hb_p2_data_rule as D


def caps(A, B):
    S = (A & B) == 1
    Dd = ((1 - A) & (1 - B)) == 1
    return np.where(S, 1, np.where(Dd, 3, 2))


def column_apply(v, cap_col):
    """One column.  v: array of shape (2^R,) over left-cut states (bit r = 1: the horizontal edge
    into row r points right, i.e. into this column).  Returns the array over right-cut states
    (bit r = 1: points right, i.e. out of this column).  Vertical edge v_r joins rows r and r+1
    (mod R); v_r = 1: points down, into row r+1."""
    R = len(cap_col)
    n = 1 << R
    # state: (cut bits, first vertical v_{R-1} (= edge into row 0 from above), previous vertical)
    # W[s, f, p]: f = v_{R-1}, p = v_{r-1}
    W = np.zeros((n, 2, 2))
    W[:, 0, 0] = v
    W[:, 1, 1] = v
    idx = np.arange(n)
    for r in range(R):
        bit = 1 << r
        h = (idx >> r) & 1
        N = np.zeros_like(W)
        last = (r == R - 1)
        for p in (0, 1):
            for vr in (0, 1):
                # (last row: v_r = v_{R-1} = f, so only f == vr survives)
                # indegree = h + (1 - h') + p + (1 - vr) = cap  =>  h' = h + p + 2 - vr - cap
                hp = h + p + 2 - vr - cap_col[r]
                ok = (hp == 0) | (hp == 1)
                tgt = (idx & ~bit) | (np.clip(hp, 0, 1) << r)
                for f in (0, 1):
                    if last and f != vr:
                        continue
                    src = W[:, f, p] * ok
                    N[:, f, vr] += np.bincount(tgt[ok], weights=src[ok], minlength=n)
        W = N
    return W[:, 0, 0] + W[:, 1, 1] if R > 0 else W.sum(axis=(1, 2))


def period_apply(v, cap):
    for c in range(cap.shape[1]):
        v = column_apply(v, cap[:, c])
    return v


def perron(cap, iters=4000, tol=1e-12):
    R = cap.shape[0]
    v = np.ones(1 << R)
    v /= v.sum()
    lam = 0.0
    for it in range(iters):
        w = period_apply(v, cap)
        s = w.sum()
        if s == 0:
            return 0.0
        new = (v + w / s)
        new /= new.sum()
        # Rayleigh-like estimate: growth of the total mass
        if it > 20 and abs(s - lam) < tol * s and np.abs(new - v).sum() < 1e-10:
            lam = s
            break
        lam = s
        v = new
    # refine: lambda = ratio on the converged vector
    w = period_apply(v, cap)
    return w.sum() / v.sum()


def trace_count(cap, k=1):
    """Number of orientations of the R x (kC) torus, as trace of T^k (small R only)."""
    R = cap.shape[0]
    tot = 0.0
    for s in range(1 << R):
        v = np.zeros(1 << R)
        v[s] = 1
        for _ in range(k):
            v = period_apply(v, cap)
        tot += v[s]
    return tot


def brute_count(cap):
    R, C = cap.shape
    N = R * C
    cnt = 0
    for bits in itertools.product((0, 1), repeat=2 * N):
        indeg = np.zeros((R, C), int)
        for r in range(R):
            for c in range(C):
                x = bits[r * C + c]                 # horizontal (r,c)->(r,c+1), 1 = right
                indeg[r, (c + 1) % C if x else c] += 1
                y = bits[N + r * C + c]             # vertical (r,c)->(r+1,c), 1 = down
                indeg[(r + 1) % R if y else r, c] += 1
        cnt += bool((indeg == cap).all())
    return cnt


def min_periods(cap):
    """Reduce a periodic array to its minimal rectangular period."""
    R, C = cap.shape
    r0 = next(d for d in range(1, R + 1) if R % d == 0 and (np.roll(cap, d, 0) == cap).all())
    c0 = next(d for d in range(1, C + 1) if C % d == 0 and (np.roll(cap, d, 1) == cap).all())
    return cap[:r0, :c0]


def cap_key(cap):
    """Canonical form under translations and the dihedral group (orientation counts and the
    cylinder entropy are invariant: reflections and transposition permute the edge directions)."""
    best = None
    for t in range(8):
        x = np.rot90(cap, t % 4)
        if t >= 4:
            x = x.T
        R, C = x.shape
        for a in range(R):
            for b in range(C):
                y = np.roll(np.roll(x, a, 0), b, 1)
                k = (y.shape, y.tobytes())
                if best is None or k < best:
                    best = k
    return best


def check_random(trials=200, seed=1):
    """trace(T) against brute force on random cap arrays with sum 2N on tori of <= 8 cells."""
    rng = np.random.default_rng(seed)
    n = 0
    for _ in range(trials):
        R, C = [(2, 2), (2, 3), (3, 2), (2, 4), (4, 2), (3, 3)][rng.integers(6)]
        if R * C > 8:
            continue
        cap = rng.integers(1, 4, size=(R, C))
        if cap.sum() != 2 * R * C:
            continue
        b = brute_count(cap)
        t = trace_count(cap)
        assert abs(b - t) < 1e-6, (cap, b, t)
        n += 1
    return n


def main(maxr=14, maxcells=800):
    t0 = time.time()
    nchk = check_random()
    print(f"check: trace(T) = brute-force orientation count on {nchk} random tori <= 8 cells "
          f"({time.time() - t0:.0f}s)")
    groups = {}
    nconf = 0
    for A, B in D.configs(30, half_only=True):
        if A.size > maxcells:
            continue
        nconf += 1
        cap = min_periods(caps(A, B))
        if cap.shape[0] > cap.shape[1]:
            cap = cap.T.copy()
        k = cap_key(cap)
        groups.setdefault(k, [cap, 0])[1] += 1
    print(f"{nconf} density-1/2 configurations (arrays <= {maxcells} cells): "
          f"{len(groups)} distinct cap arrays up to symmetry; shapes ", end='')
    shp = defaultdict(int)
    for cap, _ in groups.values():
        shp[cap.shape] += 1
    print(dict(sorted(shp.items())))
    rows = []
    skipped = 0
    for cap, mult in groups.values():
        R, C = cap.shape
        hs = []
        m = 1
        while m * R <= maxr:
            lam = perron(np.tile(cap, (m, 1)))
            hs.append((m * R, np.log(lam) / (m * R * C) if lam > 0 else float('-inf')))
            m += 1
        if not hs:
            skipped += 1
            continue
        rows.append(((R, C), hs, int((cap == 2).sum()) / cap.size, mult))
    print(f"  computed {len(rows)} (circumference <= {maxr}); skipped {skipped} with short period > {maxr} "
          f"({time.time() - t0:.0f}s)")
    best = [h[-1][1] for _, h, _, _ in rows]
    print(f"  entropy per cell at the largest circumference: min {min(best):.4f}, "
          f"median {np.median(best):.4f}, max {max(best):.4f}; zero: {sum(b < 1e-9 for b in best)}")
    print("  rotor fraction vs entropy (rotor fraction, h, R x C, multiplicity):")
    for (R, C), hs, rf, mult in sorted(rows, key=lambda x: (x[2], x[1][-1][1])):
        print(f"    {rf:.3f}  {hs[-1][1]:.4f}  {R}x{C}  x{mult}   " +
              ", ".join(f"({w}, {h:.4f})" for w, h in hs))
    print(f"  ({time.time() - t0:.0f}s)")




def plaquette_lower(cap):
    """Rigorous lower bound on the residual entropy: the largest number k of edge-disjoint directed
    plaquettes in one saturated orientation of the torus `cap` (R, C >= 2).  Reversing any subset of
    them preserves every in-degree, and on the m x m covers their translates stay edge-disjoint, so
    the entropy per cell of the periodic configuration is >= k log 2 / (R C).  MIP via scipy."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix, vstack, hstack, csr_matrix
    R, C = cap.shape
    N = R * C
    idx = np.arange(N).reshape(R, C)
    E = 2 * N
    M = lil_matrix((N, E)); rhs = cap.ravel().astype(float).copy()
    tail = np.concatenate([idx.ravel(), idx.ravel()])
    head = np.concatenate([np.roll(idx, -1, 1).ravel(), np.roll(idx, -1, 0).ravel()])
    for e in range(E):
        M[head[e], e] += 1; M[tail[e], e] -= 1; rhs[tail[e]] -= 1
    # plaquettes: (top h(r,c), right v(r,c+1), bottom h(r+1,c), left v(r,c)); cw needs (1,1,0,0)
    P = []
    for r in range(R):
        for c in range(C):
            es = [idx[r, c], N + idx[r, (c + 1) % C], idx[(r + 1) % R, c], N + idx[r, c]]
            P.append((es, (1, 1, 0, 0)))
            P.append((es, (0, 0, 1, 1)))
    nP = len(P)
    rows = []; lo = []; hi = []
    A = lil_matrix((4 * nP + E, E + nP))
    k = 0
    for j, (es, want) in enumerate(P):
        for e, w in zip(es, want):
            # y_j <= x_e (w = 1) or y_j <= 1 - x_e (w = 0)
            A[k, E + j] = 1
            A[k, e] = -1 if w else 1
            lo.append(-np.inf); hi.append(0 if w else 1); k += 1
    for j, (es, want) in enumerate(P):
        for e in es:
            A[4 * nP + e, E + j] += 1
    for e in range(E):
        lo.append(-np.inf); hi.append(1)
    A = csr_matrix(A)
    Meq = hstack([csr_matrix(M), csr_matrix((N, nP))])
    cons = [LinearConstraint(A, lo, hi), LinearConstraint(Meq, rhs, rhs)]
    obj = np.concatenate([np.zeros(E), -np.ones(nP)])
    r = milp(obj, constraints=cons, bounds=Bounds(0, 1), integrality=np.ones(E + nP),
             options={'time_limit': 600})
    if r.x is None:
        return None
    # independent verification of the certificate
    x = np.round(r.x[:E]).astype(int); y = np.round(r.x[E:]).astype(int)
    indeg = np.zeros(N, int)
    for e in range(E):
        indeg[head[e] if x[e] else tail[e]] += 1
    assert (indeg == cap.ravel()).all()
    used = np.zeros(E, int)
    for j in np.flatnonzero(y):
        es, want = P[j]
        assert all(x[e] == w for e, w in zip(es, want))
        used[es] += 1
    assert used.max() <= 1
    return int(y.sum()), r.status


def lower_main(maxcells=800):
    t0 = time.time()
    groups = {}
    for A, B in D.configs(30, half_only=True):
        if A.size > maxcells:
            continue
        cap = min_periods(caps(A, B))
        if cap.shape[0] > cap.shape[1]:
            cap = cap.T.copy()
        groups.setdefault(cap_key(cap), [cap, 0])[1] += 1
    print(f"{len(groups)} distinct cap arrays: rigorous lower bounds k log 2 / |T| from k edge-disjoint "
          f"directed plaquettes in one saturated orientation of a cover T")
    worst = None
    for cap, mult in sorted(groups.values(), key=lambda g: g[0].size):
        R0, C0 = cap.shape
        best = None
        for a in (1, 2):
            for b in (1, 2):
                if R0 * a < 2 or C0 * b < 2 or R0 * a * C0 * b > 400:
                    continue
                res = plaquette_lower(np.tile(cap, (a, b)))
                if res is None:
                    continue
                kk, st = res
                val = kk * np.log(2) / (R0 * a * C0 * b)
                if best is None or val > best[0]:
                    best = (val, kk, (R0 * a, C0 * b), st)
        print(f"  {R0}x{C0} x{mult}: " + (f"k = {best[1]} on {best[2][0]}x{best[2][1]} (status {best[3]}), "
              f"entropy >= {best[0]:.4f}" if best else "none"))
        if best is None or worst is None or best[0] < worst:
            worst = best[0] if best else 0.0
    print(f"  smallest lower bound: {worst:.4f} ({time.time() - t0:.0f}s)")


if __name__ == '__main__':
    if len(ARGV) > 1 and ARGV[1] == 'lower':
        lower_main(int(ARGV[2]) if len(ARGV) > 2 else 800)
    else:
        main(int(ARGV[1]) if len(ARGV) > 1 else 14, int(ARGV[2]) if len(ARGV) > 2 else 800)

"""The still-life flow rule on period-2 configurations: defects only near rotors (ROADMAP track B).

The half-boundary rule for still lifes (src/gol_density/data/half_boundary_rule_still.json; Lean
`stillLife_half_boundary`) assigns each orthogonal edge a flow in {-1/2, 0, 1/2} from its 3 x 4
block.  A 21-cell plus without rotors in a period-2 configuration satisfies exactly the still-life
consistency conditions (stators play live cells), so at every cell whose plus has no rotor the rule,
applied to the stator set, satisfies the HB node conditions (net >= 1 at stators, >= -1 at dead
cells; units).  Here the rule is applied to the stator indicator everywhere (rotors read as dead in
the blocks); this script checks the conditions away from rotors, and measures the remaining
charge (all within distance 2 of a rotor) and the least-cost repair (defect_transport.repair with
this rule as layer 1).
usage (from search/): python3 rotor_zone.py NMAX"""
import os
import sys
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
from gol_density import hall      # noqa: E402
os.environ.setdefault('CTX', '1x4')
import defect_transport as T      # noqa: E402
import hb_p2_data_rule as D       # noqa: E402

FLOWS, DEN = hall.half_boundary_still_rule()          # quarters; values +-2 => half-units +-1
TABLE = np.zeros(1 << 12, dtype=np.int64)
for k, v in FLOWS.items():
    TABLE[k] = v // 2                                   # half-units
OFF = [(dr, dc) for dr in (-1, 0, 1) for dc in (-1, 0, 1, 2)]


def still_flows(S):
    cH = np.zeros(S.shape, dtype=np.int64); cV = np.zeros(S.shape, dtype=np.int64)
    for i, (dr, dc) in enumerate(OFF):
        cH |= np.roll(S, (-dr, -dc), axis=(0, 1)).astype(np.int64) << i
        cV |= np.roll(S, (-dc, -dr), axis=(0, 1)).astype(np.int64) << i
    return TABLE[cH], TABLE[cV]


def rotor_distance(Rm):
    """Chebyshev distance to the nearest rotor (large where none)."""
    d = np.where(Rm, 0, 99)
    for k in range(1, 6):
        near = np.zeros_like(Rm)
        for di in range(-k, k + 1):
            for dj in range(-k, k + 1):
                near |= np.roll(Rm, (di, dj), axis=(0, 1))
        d = np.where((d == 99) & near, k, d)
    return d


def main(nmax):
    from collections import Counter
    bad_far = 0
    charge_dist = Counter()
    longest = Counter()
    total = 0
    cfgs = list(D.configs(nmax, half_only=True))
    for A, B in cfgs:
        A, B = A.astype(np.int64), B.astype(np.int64)
        S = A & B; Dd = (1 - A) & (1 - B); Rm = (S + Dd) == 0
        fH, fV = still_flows(S)
        net = fH + fV - np.roll(fH, 1, axis=1) - np.roll(fV, 1, axis=0)
        need = np.where(S == 1, 2, np.where(Dd == 1, -2, 0))
        L = need - net
        dist = rotor_distance(Rm.astype(bool))
        bad_far += int(((L > 0) & (dist > 2)).sum())
        for d in np.unique(dist[L > 0]):
            charge_dist[int(min(d, 9))] += int(L[(L > 0) & (dist == d)].sum())
        # repair with this rule as layer 1
        rule = {}
        st, defect, cost, mass, lg = repair_with(A, B, fH, fV)
        longest[lg] += 1
        total += 1
    print(f"{total} density-1/2 configurations (tori <= {nmax} cells and the 12 kinds)")
    print(f"  charged cells farther than 2 from every rotor: {bad_far} (the theorem says 0)")
    print(f"  positive charge by distance to the nearest rotor: {sorted(charge_dist.items())}")
    print(f"  longest repair path (bound), distribution: {sorted(longest.items())}")


def repair_with(A, B, fH, fV):
    """defect_transport.repair with the given layer-1 flows."""
    import scipy.sparse as sp
    INF = T.INF
    n = A.size
    R_, C_ = A.shape
    idx = np.arange(n).reshape(R_, C_)
    right, down = np.roll(idx, -1, axis=1).ravel(), np.roll(idx, -1, axis=0).ravel()
    src = np.concatenate([idx.ravel(), idx.ravel()]); dst = np.concatenate([right, down])
    ph = np.concatenate([fH.ravel(), fV.ravel()]).astype(float)
    m = len(src)
    net0 = np.zeros(n); np.add.at(net0, src, ph); np.add.at(net0, dst, -ph)
    ty = T.cell_types(A, B).ravel()
    tlo = np.where(ty == 2, 2.0, np.where(ty == 1, -2.0, 0.0))
    defect = float(np.sum(np.maximum(0, tlo - net0)))
    inc = sp.csr_matrix((np.concatenate([np.ones(m), -np.ones(m)]),
                         (np.concatenate([src, dst]), np.concatenate([np.arange(m), np.arange(m)]))), shape=(n, m))
    st, x, obj = T.solve_lp(np.ones(2 * m), sp.hstack([inc, -inc]), tlo - net0, np.full(n, INF),
                            np.zeros(2 * m), np.concatenate([1 - ph, 1 + ph]))
    if st != "Optimal":
        return st, defect, None, 0, -2
    p, q = x[:m], x[m:]
    fu = np.concatenate([src[p > 1e-9], dst[q > 1e-9]]); fv = np.concatenate([dst[p > 1e-9], src[q > 1e-9]])
    div = np.zeros(n); np.add.at(div, src, p - q); np.add.at(div, dst, q - p)
    return st, defect, obj, float(div[div > 0].sum()), T.dag_longest(n, fu, fv)


if __name__ == '__main__':
    main(int(sys.argv[1]))

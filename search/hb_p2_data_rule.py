"""Does a local edge-flow rule for HB fit every known period-2 configuration? (ROADMAP track B.)

The still-life rule (`hb_still_rule.py`) has edge context the 3 x 4 block around the edge.  Here the
context is that block in both generations (24 bits, identified under the exchange of the
generations), and the constraints are: net outflow >= 1 at stators, in [-1, 0] at dead cells, = 0 at
rotors, |flow| <= c.  The LP minimizes c over the cell constraints of every period-2 orbit on the
tori with <= NMAX cells (torus/p2dump) and of the 12 known kinds of density-1/2 configuration.
A rule with c = 1/2 on all consistent patches would be a window certificate of value 1/2, which the
fakes forbid; this measures whether real configurations alone already need more.
usage (from search/): [CTX=RxC] python3 hb_p2_data_rule.py NMAX"""
import os
import subprocess
import sys
import time
import numpy as np
import scipy.sparse as sp
import highspy

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'torus'))
sys.path.insert(0, os.path.join(HERE, '..', 'src'))
# CTX=RxC: the R x C block around the edge (R odd; C = 2: the two end cells' columns, 4: one more
# column on each side); default 3x4 as for still lifes
_R, _C = map(int, os.environ.get('CTX', '3x4').split('x'))
OFFH = [(dr, dc) for dr in range(-(_R // 2), _R // 2 + 1) for dc in range(1 - _C // 2, 1 + _C // 2)]
NB = len(OFFH)


CACHE = os.path.join(HERE, 'torus', 'p2cache')


def p2dump_cached(a, b, s, still=False):
    """Output of torus/p2dump for the lattice <(a,0),(s,b)>, cached on disk: p2dump enumerates all
    2^(a b) states, which dominates every run that reads the tori with 29-30 cells."""
    os.makedirs(CACHE, exist_ok=True)
    f = os.path.join(CACHE, f"{'still_' if still else ''}{a}_{b}_{s}.txt")
    if os.path.exists(f):
        return open(f).read()
    env = dict(os.environ, STILL='1') if still else {k: v for k, v in os.environ.items() if k != 'STILL'}
    out = subprocess.run(['./p2dump', str(a), str(b), str(s)], capture_output=True, text=True,
                         cwd=os.path.join(HERE, 'torus'), env=env).stdout
    with open(f + '.tmp', 'w') as fh:
        fh.write(out)
    os.replace(f + '.tmp', f)
    return out


def configs(nmax, half_only=False):
    """Every period-2 orbit on the tori with <= nmax cells, then the 12 kinds; with half_only, only
    those of density exactly 1/2 (decided from the popcount of the two stored phases, before any
    array is built)."""
    from bg_defects import torus_to_square, step
    lat = []
    for ln in open(os.path.join(HERE, 'torus', 'cycles_1_30.log')):
        if ln.startswith('lattice'):
            v = dict(kv.split('=') for kv in ln.split()[1:5])
            if 3 <= int(v['N']) <= nmax:
                lat.append((int(v['a']), int(v['b']), int(v['s'])))
    for a, b, s in lat:
        out = p2dump_cached(a, b, s)
        for ln in out.splitlines():
            if ln.startswith('P2'):
                _, _, _, _, x, y = ln.split()
                if half_only and bin(int(x)).count('1') + bin(int(y)).count('1') != a * b:
                    continue
                yield torus_to_square(a, b, s, int(x)).astype(np.int64), torus_to_square(a, b, s, int(y)).astype(np.int64)
    import half_flow
    for name, A, B in half_flow.configurations():
        if 'h1_' not in name:
            yield A.astype(np.int64), B.astype(np.int64)


def contexts(A, B):
    def ctx(G, transpose):
        out = np.zeros(G.shape, dtype=np.int64)
        for i, (dr, dc) in enumerate(OFFH):
            sh = (dc, dr) if transpose else (dr, dc)
            out |= np.roll(G, (-sh[0], -sh[1]), axis=(0, 1)) << i
        return out
    res = []
    for tr in (False, True):
        a, b = ctx(A, tr), ctx(B, tr)
        res.append(np.minimum(a | (b << NB), b | (a << NB)))     # exchange of the generations
    return res


def main(nmax):
    t0 = time.time()
    rows = set()
    for A, B in configs(nmax):
        H, V = contexts(A, B)
        Hl, Vu = np.roll(H, (0, 1), axis=(0, 1)), np.roll(V, (1, 0), axis=(0, 1))
        ty = (A & B) * 2 + ((1 - A) & (1 - B)) * 1          # 2 stator, 1 dead, 0 rotor
        rows.update(zip(ty.ravel().tolist(), H.ravel().tolist(), V.ravel().tolist(),
                        Hl.ravel().tolist(), Vu.ravel().tolist()))
    keyH = sorted({r[1] for r in rows} | {r[3] for r in rows})
    keyV = sorted({r[2] for r in rows} | {r[4] for r in rows})
    hi = {k: i for i, k in enumerate(keyH)}
    vi = {k: len(keyH) + i for i, k in enumerate(keyV)}
    nv = len(keyH) + len(keyV)
    print(f"tori <= {nmax} cells and the 12 kinds: {len(rows)} distinct cell constraints, {nv} edge contexts ({time.time() - t0:.0f}s)", flush=True)
    inf = highspy.kHighsInf
    R, C, Vv, lo, up = [], [], [], [], []
    for r, (t, h0, v0, hl, vu) in enumerate(rows):
        coef = {}
        for j, s in ((hi[h0], 1), (vi[v0], 1), (hi[hl], -1), (vi[vu], -1)):
            coef[j] = coef.get(j, 0) + s
        for j, s in coef.items():
            if s:
                R.append(r); C.append(j); Vv.append(s)
        lo.append({2: 1, 1: -1, 0: 0}[t]); up.append({2: inf, 1: 0, 0: 0}[t])
    r = len(rows)
    for j in range(nv):
        R += [r, r, r + 1, r + 1]; C += [j, nv, j, nv]; Vv += [1, -1, -1, -1]
        lo += [-inf, -inf]; up += [0, 0]; r += 2
    M = sp.csc_matrix((np.array(Vv, float), (R, C)), shape=(r, nv + 1))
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
    val = h.getInfo().objective_function_value if st == "Optimal" else float('nan')
    print(f"least edge capacity of a {_R}x{_C} pair-context rule fitting all of them: {val:.6f} ({st}, {time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]))

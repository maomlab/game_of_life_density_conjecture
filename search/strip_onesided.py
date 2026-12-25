"""Deep memory on one row pair of the strip only (2026-12-25).

The certificate inequality, summed over the rows of a configuration x and of its vertical flip vx, holds for both; their
average needs only that the potentials of the two row pairs of a strip satisfy

    phi_P(w) + phi_Q(vw) + phi_P(vw) + phi_Q(w) = 0    for every row-pair word w

(phi_P: top pair; phi_Q: bottom pair, read upside down).  So the two pairs may run in different automata, P deep and Q coarse:
phi_P = o_P + e(coarse state), phi_Q = o_Q - e, with o_P, o_Q odd under the flip and e even.  The rows then grow with the
number of deep states and not with that of pairs of them.  P must refine Q.  With P = Q this is the LP of
strip_implicit_lp.py without the flip folded (same value: the control).  Small window sets only (sparse matrix).

usage: BASE_CLASSES=W.json python3 search/strip_onesided.py P Q     P, Q: tables (.npz with tab, or an edge file .tab)
       [TOL=1e-5] [MAXIT=30000] [OMEGA_MIN=1e-4] [TLIM=seconds] [DRY=1: sizes only]"""
import os
import subprocess
import sys
import tempfile
import time

import numpy as np
import scipy.sparse as sp

sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'), os.path.dirname(os.path.abspath(__file__))]
import strip_implicit_lp as L        # noqa: E402
import strip_sym as SY               # noqa: E402
from gol_density import pairwin, pdhg          # noqa: E402
from gol_density import strips as S  # noqa: E402

T0 = time.time()
say = lambda m: print(f'{m} ({time.time() - T0:.0f}s)', flush=True)   # noqa: E731
M25 = np.int64(0x1FFFFFF)


def table(f):
    if f.endswith('.npz'):
        return np.load(f)['tab'].astype(np.int64)
    return np.fromfile(f, dtype=np.int32, offset=4).reshape(-1, 16).astype(np.int64)


def over(tp, tq):
    """The state of Q under every state of P."""
    m = np.full(len(tp), -1, dtype=np.int64)
    m[0], todo = 0, np.array([0])
    while len(todo):
        n, r = tp[todo], tq[m[todo]]
        ok = n >= 0
        assert (r[ok] >= 0).all(), 'P does not refine Q'
        q, r = n[ok], r[ok]
        new = m[q] < 0
        m[q[new]] = r[new]
        assert (m[q] == r).all(), 'P does not refine Q'
        todo = np.unique(q[new])
    return np.maximum(m, 0)


def graph(W, tp, sp_, tq, sq):
    wl = np.zeros(1 << 18, dtype=np.uint8)
    lut = np.full(1 << 18, -1, dtype=np.int64)
    for i, w in enumerate(np.asarray(W).tolist()):
        a, b, c = S.window_letters(w)
        wl[a << 12 | b << 6 | c], lut[a << 12 | b << 6 | c] = 1, i
    with tempfile.TemporaryDirectory(dir=os.environ.get('EDGES_DIR')) as td:
        f = [os.path.join(td, x) for x in ('wl', 'tp', 'sp', 'tq', 'sq', 'o')]
        wl.tofile(f[0])
        for t, s, i in ((tp, sp_, 1), (tq, sq, 3)):
            np.concatenate([[len(t)], t.ravel()]).astype(np.int32).tofile(f[i])
            s.astype(np.int32).tofile(f[i + 1])
        r = subprocess.run([L.binary('pair_orbits'), *f, os.environ.get('LOG2CAP', '26')], check=True, capture_output=True, text=True)
        say(' / '.join(x for x in r.stderr.strip().split('\n')[-1:]))
        rd = lambda e, t: np.fromfile(f'{f[5]}.{e}', dtype=t)   # noqa: E731
        return lut, rd('key', np.uint64).astype(np.int64), rd('deg', np.uint8), rd('c', np.uint8).astype(np.int64), rd('dst', np.uint32).astype(np.int64)


def main():
    W = L.read_classes(os.environ['BASE_CLASSES'])
    tp, tq = table(sys.argv[1]), table(sys.argv[2])
    pi = over(tp, tq)
    sP, _, repP, sgnP, zP = L.phi_space(tp)
    sQ, vQ, repQ, sgnQ, zQ = L.phi_space(tq)
    lut, key, deg, c, dst = graph(W, tp, sP, tq, sQ)
    say(f'{len(W)} windows; P {len(tp)} states, Q {len(tq)}: {len(key)} vertices, {len(c)} rows (generation swap folded)')
    if os.environ.get('DRY'):
        return
    TOP, BOT = S._topbot()
    bot = np.array([SY.flip_pair(int(g)) for g in BOT])
    n, src = len(c), np.repeat(np.arange(len(key)), deg)
    a, b, p, q = (key >> 56)[src], ((key >> 50) & 63)[src], ((key >> 25) & M25)[src], (key & M25)[src]
    w = lut[a << 12 | b << 6 | c]
    jp, jq, je = p * 16 + np.asarray(TOP)[c], q * 16 + bot[c], pi[p] * 16 + np.asarray(TOP)[c]
    # e: even under the flip and the swap
    from strip_marked import letter_perms
    gs, gf = letter_perms(16)
    j = np.arange(len(tq) * 16)
    js, jv = sQ[j // 16] * 16 + gs[j % 16], vQ[j // 16] * 16 + gf[j % 16]
    repE = np.stack([j, js, jv, js[jv]]).min(axis=0)
    # f: one value per swap orbit of windows, weighted sum 0 on every class
    col = lambda d: np.array([SY.swap_col(int(x)) for x in d])   # noqa: E731
    abc = np.array([S.window_letters(int(x)) for x in W])
    sw = lut[col(abc[:, 0]) << 12 | col(abc[:, 1]) << 6 | col(abc[:, 2])]
    orb = np.minimum(np.arange(len(W)), sw)
    cls = pairwin.canon_table()[np.asarray(W)]
    reps = np.flatnonzero(orb == np.arange(len(W)))
    size = np.bincount(orb, minlength=len(W))
    first = {}
    fr, fc, fv = [], [], []
    for r in reps.tolist():
        k = int(cls[r])
        if k not in first:
            first[k] = r
        else:
            fr += [r, first[k]]; fc += [r, r]; fv += [1.0, -size[r] / size[first[k]]]   # noqa: E702
    F = sp.csr_matrix((fv, (fr, fc)), shape=(len(W), len(W)))[orb]
    I = np.arange(n)
    one = np.ones(n)
    H = sp.csr_matrix((np.concatenate([one, -one]), (np.concatenate([I, I]), np.concatenate([dst, src]))), shape=(n, len(key)))
    oP = sp.csr_matrix((np.where(zP, 0, sgnP)[jp].astype(float), (I, repP[jp])), shape=(n, len(tp) * 16))
    oQ = sp.csr_matrix((np.where(zQ, 0, sgnQ)[jq].astype(float), (I, repQ[jq])), shape=(n, len(tq) * 16))
    E = sp.csr_matrix((np.concatenate([one, -one]), (np.concatenate([I, I]), np.concatenate([repE[je], repE[jq]]))), shape=(n, len(tq) * 16))
    A = sp.hstack([-sp.csr_matrix(one[:, None]), H, oP, oQ, E, F[w]], format='csr')
    A.sum_duplicates()
    A.eliminate_zeros()
    keep = np.flatnonzero(np.bincount(A.indices, minlength=A.shape[1]))
    A = A[:, keep]
    chi = np.array([S.chi_of_letter(x) for x in range(64)])[b]
    cost = np.zeros(A.shape[1])
    cost[0] = 1
    say(f'LP: {A.shape[0]} rows, {A.shape[1]} columns, {A.nnz} entries')
    op = pdhg.SparseOperator(A, -chi.astype(float), cost, device=os.environ.get('DEV'))
    res = pdhg.solve_operator_halpern(op, tol=float(os.environ.get('TOL', '1e-5')), max_iter=int(os.environ.get('MAXIT', '30000')), omega0=1e-3,
                                      omega_min=float(os.environ.get('OMEGA_MIN', '1e-4')), time_limit=float(os.environ.get('TLIM', '1e9')), verbose=True,
                                      log=say, log_every=float(os.environ.get('LOG_EVERY', '30')))
    say(f'RESULT rows {n} eta {float(res.primal_obj):.6f} / {float(res.dual_obj):.6f} kkt {res.kkt:.1e} after {res.iterations} its')


if __name__ == '__main__':
    main()

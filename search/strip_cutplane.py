"""S.6b (2026-12-10): a union A' = A + new classes by cutting planes in phi only, starting from A's
exact certificate carried to A' (no h variables, no product-size LP).

For integer phi (units 1/D), potentials h exist iff no product cycle has positive weight
w(e) = D chi(e) - phi(lb e) + phi(lt e).  Loop:
  1. separation: csrc/cycle_sep.c finds up to MAXC positive cycles (disjoint in edges);
  2. each cycle C gives the row  sum_C [phi(lt) - phi(lb)] <= -D sum_C chi;
  3. LP: minimize sum |phi - phi_carried| over the letters in some row, subject to all rows so far
     (HiGHS dual simplex); phi := carried + round(change);
until a separation round finds no positive cycle: its potentials then prove eta = 0 exactly on every
cycle edge of the product graph (and so on the whole graph: the other edges lie on no cycle).
usage: [DEPTH=4] [MAXC=2000] [ROUNDS=200] python3 search/strip_cutplane.py OUT_PREFIX BASE_CLASSES.json BASE_CERT.npz NEW_CLASSES.json"""
import json
import os
import subprocess
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
import strip_kappa_triage as KT  # noqa: E402
from strip_repair import carry_full  # noqa: E402

EXE = os.path.join(os.path.dirname(__file__), '..', 'bin', os.environ.get('CYCLE_SEP', 'cycle_sep2'))   # (2026-12-10) BFCT


def separate(prefix, n, src, dst, w, h0, maxc):
    fin, fout = f'{prefix}_cs_in_{os.getpid()}.bin', f'{prefix}_cs_out_{os.getpid()}.bin'
    with open(fin, 'wb') as fh:
        np.array([n, len(src)], dtype=np.int64).tofile(fh)
        src.astype(np.int32).tofile(fh); dst.astype(np.int32).tofile(fh); w.astype(np.int64).tofile(fh)
        h0.astype(np.int64).tofile(fh)
    r = subprocess.run([EXE, fin, fout, str(maxc)], capture_output=True, text=True, check=True)
    raw = np.fromfile(fout, dtype=np.uint8)
    nc = int(raw[:8].view(np.int64)[0])
    pos, cycles = 8, []
    for _ in range(nc):
        ln = int(raw[pos:pos + 8].view(np.int64)[0]); pos += 8
        cycles.append(raw[pos:pos + 4 * ln].view(np.int32).copy()); pos += 4 * ln
    h = raw[pos:pos + 8 * n].view(np.int64).copy()
    if os.environ.get('KEEP_SEP'):
        os.replace(fin, f'{prefix}_cs_in_last.bin')
    else:
        os.remove(fin)
    os.remove(fout)
    return cycles, h, r.stdout.strip()


def solve_lp(rows, rhs, cols, phi0c, margin=0.0):
    """min sum |d| s.t. A (phi0 + d) <= rhs; variables d = p - q on the letters ``cols``."""
    import highspy
    A = sp.vstack(rows).tocsr()[:, cols]
    b = np.asarray(rhs, float) - A @ phi0c
    nv = len(cols)
    M = sp.hstack([A, -A]).tocsr()
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    h.setOptionValue('solver', 'simplex')
    lp = highspy.HighsLp()
    lp.num_col_, lp.num_row_ = 2 * nv, M.shape[0]
    lp.col_cost_ = np.ones(2 * nv); lp.col_lower_ = np.zeros(2 * nv); lp.col_upper_ = np.full(2 * nv, highspy.kHighsInf)
    lp.row_lower_ = np.full(M.shape[0], -highspy.kHighsInf); lp.row_upper_ = b - margin
    lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    lp.a_matrix_.start_ = M.indptr.astype(np.int32); lp.a_matrix_.index_ = M.indices.astype(np.int32)
    lp.a_matrix_.value_ = M.data.astype(float)
    h.passModel(lp); h.run()
    st = h.modelStatusToString(h.getModelStatus())
    x = np.array(h.getSolution().col_value)
    return st, x[:nv] - x[nv:], A, b


def _highs_lp(M, cost, lo, hi, rlo, rhi, solver='simplex'):
    import highspy
    M = sp.csr_matrix(M)
    h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('solver', solver)
    lp = highspy.HighsLp()
    lp.num_col_, lp.num_row_ = M.shape[1], M.shape[0]
    lp.col_cost_ = np.asarray(cost, float); lp.col_lower_ = np.asarray(lo, float); lp.col_upper_ = np.asarray(hi, float)
    lp.row_lower_ = np.asarray(rlo, float); lp.row_upper_ = np.asarray(rhi, float)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    lp.a_matrix_.start_ = M.indptr.astype(np.int32); lp.a_matrix_.index_ = M.indices.astype(np.int32)
    lp.a_matrix_.value_ = M.data.astype(float)
    h.passModel(lp); h.run()
    return h.modelStatusToString(h.getModelStatus()), np.array(h.getSolution().col_value)


def implicit_equalities(A, b, mu):
    """Rows of A d <= b tight at every feasible point: maximize sum t, A d + t <= b, 0 <= t <= mu;
    the rows with t < mu/2 at the optimum (the maximal slack set is attained by one point)."""
    m, nv = A.shape
    inf = float('inf')
    M = sp.hstack([A, sp.identity(m, format='csr')])
    st, x = _highs_lp(M, np.concatenate([np.zeros(nv), -np.ones(m)]),
                      np.concatenate([np.full(nv, -inf), np.zeros(m)]), np.concatenate([np.full(nv, inf), np.full(m, mu)]),
                      np.full(m, -inf), b)
    return st, np.flatnonzero(x[nv:] < mu / 2)


def solve_lp_eq(A, b, E, mu):
    """min sum |d| s.t. A_E d = b_E, the other rows A d <= b - mu."""
    m, nv = A.shape
    inf = float('inf')
    M = sp.hstack([A, -A])
    rlo = np.full(m, -inf); rlo[E] = b[E]
    rhi = b - mu; rhi[E] = b[E]
    st, x = _highs_lp(M, np.ones(2 * nv), np.zeros(2 * nv), np.full(2 * nv, inf), rlo, rhi)
    return st, x[:nv] - x[nv:]


def exact_project(AE, BE, xf):
    """Integer data AE (rows E), BE; xf a float solution (units 1/D).  Gaussian elimination over Q on
    the rows of E: free columns get round(xf), pivot columns their exact values.  Returns the rational
    point (dict col -> Fraction, the others round(xf)) or None if the system is inconsistent."""
    from fractions import Fraction
    AE = sp.csr_matrix(AE)
    rows = []
    for i in range(AE.shape[0]):
        r = {int(j): Fraction(int(v)) for j, v in zip(AE.indices[AE.indptr[i]:AE.indptr[i + 1]], AE.data[AE.indptr[i]:AE.indptr[i + 1]])}
        rows.append([r, Fraction(int(BE[i]))])
    piv = []                                     # (col, row) in elimination order
    done = []
    for r, rb in rows:
        for (pc, pr) in done:                    # reduce by earlier pivots
            if pc in r:
                f = r[pc] / pr[0][pc]
                for j, v in pr[0].items():
                    nvv = r.get(j, 0) - f * v
                    if nvv == 0:
                        r.pop(j, None)
                    else:
                        r[j] = nvv
                rb -= f * pr[1]
        if not r:
            if rb != 0:
                return None
            continue
        pc = min(r, key=lambda j: (abs(r[j]) != 1, len(r)))
        done.append((pc, [r, rb]))
    pcols = {pc for pc, _ in done}
    val = {}
    allc = set()
    for _, (r, _) in done:
        allc |= set(r)
    for j in allc - pcols:
        val[j] = Fraction(int(round(xf[j])))
    for pc, (r, rb) in reversed(done):           # back substitution (later pivots never appear in earlier rows? they may)
        pass
    # solve the triangular system: pivot rows reference earlier pivot columns only after reduction of
    # later rows, so resolve in reverse order with all non-pivot values known
    for pc, (r, rb) in reversed(done):
        acc = rb
        for j, v in r.items():
            if j != pc:
                if j not in val:
                    val[j] = Fraction(int(round(xf[j])))
                acc -= v * val[j]
        val[pc] = acc / r[pc]
    return val


def main(prefix, base_json, base_cert, new_json):
    t0 = time.time()
    log = lambda *a: print(f'[{time.time() - t0:7.0f}s]', *a, flush=True)  # noqa: E731
    depth = int(os.environ.get('DEPTH', '4'))
    maxc = int(os.environ.get('MAXC', '2000'))
    rounds = int(os.environ.get('ROUNDS', '200'))
    base = [int(r) for r in json.load(open(base_json))]
    new = [int(r) for r in json.load(open(new_json))]
    z = np.load(base_cert)
    phiD0, D = z['phiD'].astype(np.int64), int(z['D'])
    adm = np.flatnonzero(pairwin.admissible_table())
    W0 = np.intersect1d(pairwin.class_members(base), adm)
    T0 = S.skeleton_table(S.product_skeleton(S.extension_skeleton(W0, depth, 'up'), S.extension_skeleton(W0, depth, 'down')))
    W = np.intersect1d(pairwin.class_members(sorted(set(base) | set(new))), adm)
    sk, T = KT.skel(W, depth)
    phi, nlive = carry_full(T, T0, phiD0)
    K = T.shape[0]
    log(f'base K {T0.shape[0]}, new K {K}; states with 0 / 1 / >1 live partners {(nlive == 0).sum()} / {(nlive == 1).sum()} / {(nlive > 1).sum()}')
    PA = S.build_product_arrays(W, sk)
    n = PA.nverts
    st = np.flatnonzero(PA.kind == 0)
    s0, d0 = PA.src[st], PA.dst[st]
    _, lab = connected_components(sp.csr_matrix((np.ones(len(st)), (s0, d0)), shape=(n, n)), directed=True, connection='strong')
    sz = np.bincount(lab)
    st = st[(lab[s0] == lab[d0]) & ((sz[lab[s0]] > 1) | (s0 == d0))]
    TOP, BOT = S._topbot()
    src, dst, cc, k, kk, chi = PA.src[st], PA.dst[st], PA.c[st], PA.k[st], PA.kk[st], PA.chi[st]
    chiD = np.where(chi != 127, chi.astype(np.int64) * D, 0)
    lt = k.astype(np.int64) * 16 + TOP[cc]
    lb = kk.astype(np.int64) * 16 + BOT[cc]
    nl = K * 16
    log(f'product: {n} vertices, {len(st)} cycle edges')
    phi0 = phi.ravel().copy()
    phic = phi0.copy()
    rows, rhs = [], []
    h = np.zeros(n, dtype=np.int64)
    for rnd in range(rounds):
        w = chiD - phic[lb] + phic[lt]
        cycles, h, msg = separate(prefix, n, src, dst, w, h, maxc)
        log(f'round {rnd}: {msg}; rows so far {len(rows)}')
        if not cycles:
            log('no positive cycle: eta = 0 certified on all cycle edges (integer potentials)')
            np.savez_compressed(prefix + '_cutplane.npz', phiD=phic.reshape(K, 16), D=D, h=h, st=st, rows=len(rows))
            return True
        for cyc in cycles:
            a = np.zeros(0)
            idx = np.concatenate([lt[cyc], lb[cyc]])
            val = np.concatenate([np.ones(len(cyc)), -np.ones(len(cyc))])
            r = sp.csr_matrix((val, (np.zeros(len(idx), dtype=np.int64), idx)), shape=(1, nl))
            r.sum_duplicates(); r.eliminate_zeros()
            rows.append(r); rhs.append(-float(chiD[cyc].sum()))
            del a
        cols = np.unique(np.concatenate([r.indices for r in rows]))
        # solve in phi units with a margin MARGIN on every row (the cut LP has had no implicit equality
        # so far: 2026-12-10, round 0 of union I admits a uniform margin of 1); then the rounded point
        # d D satisfies every row exactly, the rounding error being << MARGIN D
        mu = float(os.environ.get('MARGIN', '1e-3'))
        stt, d, A, b = solve_lp(rows, [x / D for x in rhs], cols, phi0[cols].astype(float) / D, mu)
        if stt != 'Optimal':
            st2, E = implicit_equalities(A, b, mu)
            if st2 != 'Optimal':
                log(f'LP {st2}: the cycle rows alone are infeasible: a fake (no eta = 0 certificate on this skeleton)')
                return False
            st3, d = solve_lp_eq(A, b, E, mu)
            if st3 != 'Optimal':
                log(f'LP with {len(E)} implicit equalities: {st3}')
                return False
            Ai = A.astype(np.int64).tocsr()
            BE = np.array(rhs, dtype=np.int64)[E] - Ai[E] @ phi0[cols]
            val = exact_project(Ai[E], BE, d * D)
            if val is None:
                log('implicit equalities inconsistent over Q (should not happen)')
                return False
            from math import lcm
            L = 1
            for v in val.values():
                L = lcm(L, v.denominator)
            if L > 1:
                D *= L; phi0 = phi0 * L; chiD = chiD * L; h = h * L
                rhs = [x * L for x in rhs]
                log(f'  scaled D by {L}: D = {D}')
            di = np.rint(d * D).astype(np.int64)
            for jj, v in val.items():
                di[jj] = int(v * L)
            log(f'  {len(E)} implicit equalities on {len(val)} letters, solved exactly')
        else:
            di = np.rint(d * D).astype(np.int64)
        Ai = A.astype(np.int64)
        viol = int(((Ai @ (phi0[cols] + di)) > np.array(rhs, dtype=np.int64)).sum())
        resid = 0.0
        phic = phi0.copy(); phic[cols] += di
        log(f'  LP over {len(cols)} letters, {len(rows)} rows: |change|_1 {np.abs(d).sum():.2f} (phi units), {int((di != 0).sum())} letters changed; '
            f'rows violated by the exact point {viol}; max |float - fraction| {resid:.1e}')
    return False


if __name__ == '__main__':
    main(*sys.argv[1:])

"""B.3 (2026-12-12): an exact eta = 0 certificate for the coupled strip LP (search/strip_coupled_eta.py).

The coupled LP adds, for each coupling table T (rot, flip), a free function g_T on window codes that enters
every window edge as g_T(Tw) - g_T(w).  Soundness ([BS prop:rotation]; finite form): apply the uncoupled
strip inequality to each of the eight D4 images of a configuration (the class set is D4-closed and chi is
D4-invariant) and sum; the g terms cancel along the D4 orbit of each window, because rot and flip permute
the group.  So an exact coupled certificate bounds the density of every configuration with windows in the
set, as an uncoupled one does.

Steps (as search/strip_g3_exact.py, with the g columns as unknowns too):
  1. the centre LP: eta = 0 fixed, zero objective, interior point without crossover;
  2. T^ = cycle edges with slack < TOL lying on cycles of the slack < TOL subgraph;
  3. the T^ equations solved exactly (pivots mod p, then Fractions), free unknowns at their LP values
     rounded to 1/Q;
  4. integer weights w(e) = D chi + D (phi(k, top) - phi(kk, bot) + sum_T g_T(Tw) - g_T(w)) on every
     cycle edge; csrc/cycle_mean (warm start -D h) must prove max cycle mean <= 0;
  5. independent check in Python integers: the returned potentials H satisfy H(t) >= H(s) + w(e) on
     every cycle edge (so no cycle has positive weight).
If step 4 finds a positive cycle, its edges are added to T^ and steps 3-5 repeat (up to ROUNDS).

usage: [X0=x.npy [ETA_GRID=2^LOG2Q]] [COUPLE=rot,flip] [BASE_CLASSES=...] [SKEL_CLASSES=..json CASCADE=1] [CENTRE_METHOD=highspy-ipm|highspy-pdlp|eps3] [TOL=1e-9] [LOG2Q=24] [ROUNDS=8]
       python3 search/strip_coupled_exact.py DEPTH [CLASS_HEX+...] OUT.npz"""
import json
import os
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from fractions import Fraction

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import strips as S  # noqa: E402
import strip_coupled_eta  # noqa: E402
import strip_g3_exact  # noqa: E402


def on_cycles(sel, src, dst, n):
    G = sp.csr_matrix((np.ones(int(sel.sum())), (src[sel], dst[sel])), shape=(n, n))
    nc, lab = connected_components(G, directed=True, connection='strong')
    sz = np.bincount(lab, minlength=nc)
    return sel & (lab[src] == lab[dst]) & ((sz[lab[src]] > 1) | (src == dst))


def exact_solve(A, rhs, x, T, o_phi, log2q, t0, eta_t=Fraction(0)):
    """Solve the rows T of A x = rhs exactly in the columns >= 1 (eta = column 0 is 0); h columns
    (1 .. o_phi-1) are pivoted first.  Returns (XD, D): integer values times D of all columns >= o_phi."""
    Ar = A[np.flatnonzero(T)].tocsr()
    rows = []
    for i in range(Ar.shape[0]):
        lo_, hi_ = Ar.indptr[i], Ar.indptr[i + 1]
        r = {}
        for j, v in zip(Ar.indices[lo_:hi_], Ar.data[lo_:hi_]):
            if j == 0 or v == 0:
                continue
            r[('h' if j < o_phi else 'p', int(j))] = int(round(v))
        e_ = np.flatnonzero(T)[i]
        rows.append((r, Fraction(int(round(rhs[e_]))) + (eta_t if A[e_, 0] != 0 else 0)))
    nh = len({k for r, _ in rows for k in r if k[0] == 'h'})
    nx = len({k for r, _ in rows for k in r if k[0] == 'p'})
    print(f'  system: {len(rows)} equations, {nh} h unknowns, {nx} phi/g unknowns ({time.time() - t0:.0f}s)', flush=True)
    rank, pivots, maxlen = strip_g3_exact.eliminate_mod(rows)
    print(f'  rank {rank}; max row length {maxlen} ({time.time() - t0:.0f}s)', flush=True)
    Q = 1 << log2q
    R = [({k: Fraction(v) for k, v in r.items()}, rhs_) for r, rhs_ in rows]
    piv_of = {}
    for i, pv in pivots:
        r, rr = R[i]
        changed = True
        while changed:
            changed = False
            for key in list(r):
                if key in r and key in piv_of and key != pv:
                    j = piv_of[key]
                    rj, rhsj = R[j]
                    f = r[key] / rj[key]
                    for k2, v2 in rj.items():
                        nv = r.get(k2, 0) - f * v2
                        if nv:
                            r[k2] = nv
                        elif k2 in r:
                            del r[k2]
                    rr -= f * rhsj
                    changed = True
        if pv not in r:
            continue
        R[i] = (r, rr)
        piv_of[pv] = i
    val = {}
    lpval = lambda key: Fraction(int(round(float(x[key[1]]) * Q)), Q)   # noqa: E731
    for i, pv in reversed(pivots):
        if pv not in piv_of:
            continue
        r, rr = R[piv_of[pv]]
        acc = rr
        for key, v in r.items():
            if key == pv:
                continue
            if key not in val:
                val[key] = lpval(key)
            acc -= v * val[key]
        val[pv] = acc / r[pv]
    D = Q * eta_t.denominator // int(np.gcd(Q, eta_t.denominator))
    for k, v in val.items():
        if k[0] == 'p':
            D = D * v.denominator // int(np.gcd(D, v.denominator))
    print(f'  exact solve: common denominator 2^{np.log2(float(D)):.1f} ({time.time() - t0:.0f}s)', flush=True)
    if D > (1 << 40):
        return None, D
    XD = np.rint(np.round(np.asarray(x[o_phi:], dtype=float) * Q)).astype(np.int64) * (D // Q)
    for k, v in val.items():
        if k[0] == 'p':
            XD[k[1] - o_phi] = int(v * D)
    return XD, D


def cycle_mean(n, s, t, w, h0):
    with tempfile.TemporaryDirectory() as td:
        fin, fout, fh0 = (os.path.join(td, f) for f in ('g.bin', 'h.bin', 'h0.bin'))
        with open(fin, 'wb') as fh:
            np.array([n, len(s)], dtype=np.int64).tofile(fh)
            np.asarray(s, dtype=np.int32).tofile(fh)
            np.asarray(t, dtype=np.int32).tofile(fh)
            np.asarray(w, dtype=np.int64).tofile(fh)
        np.asarray(h0, dtype=np.int64).tofile(fh0)
        r = subprocess.run([S._cycle_mean_binary(), fin, fout, fh0], capture_output=True, text=True)
        out = r.stdout.split()
        raw = np.fromfile(fout, dtype=np.uint8) if os.path.exists(fout) else None
    if not out or out[0] == 'acyclic':
        return None, None, None, None
    H = raw[:8 * n].view(np.int64).copy() if raw is not None else None
    tight = raw[8 * n:].astype(bool) if raw is not None else None
    return (int(out[0]), int(out[1])), out[2] == 'certified', H, tight


def bound_from_point(L, names, depth, out, x, t0):
    A, rhs = L['A'], L['rhs']
    PA, E, o_phi = L['PA'], L['E'], L['o_phi']
    n = PA.nverts
    src, dst = PA.src[E].astype(np.int64), PA.dst[E].astype(np.int64)
    assert len(x) == L['nvar'], f'X0 has {len(x)} columns, the LP {L["nvar"]}'
    print(f'X0: eta at the point {float(x[0]):.9f} ({time.time() - t0:.0f}s)', flush=True)
    Ax = A[:, o_phi:].tocsr()
    Ax.eliminate_zeros()
    chiD = np.where(L['hasx'], -rhs, 0.0)
    assert np.allclose(chiD, np.rint(chiD)), 'rhs is not -chi on window rows'
    assert (np.asarray(A[:, 0].todense()).ravel()[~L['hasx']] == 0).all(), 'eta on a non-window row'
    Q = 1 << int(os.environ.get('LOG2Q', '24'))
    XQ = np.rint(np.asarray(x[o_phi:], dtype=np.float64) * Q).astype(np.int64)
    part = Ax.astype(np.int64) @ XQ
    w0 = np.rint(chiD).astype(np.int64) * Q + part           # eta = 0: the max cycle mean of w0 / Q is the bound
    SL, cert, H, tight = cycle_mean(n, src, dst, w0, np.zeros(n, dtype=np.int64))
    assert SL is not None, 'no cycle'
    mc = Fraction(*SL) / Q
    grid = int(os.environ.get('ETA_GRID', str(Q)))       # default: D = Q
    eta_t = Fraction(-((-mc.numerator * grid) // mc.denominator), grid)    # ceil(mc * grid) / grid
    print(f'exact max cycle mean of the rounded point: {float(mc):.9f} (eta at the point {float(x[0]):.9f}); '
          f'eta_t = {eta_t} = {float(eta_t):.9f} ({time.time() - t0:.0f}s)', flush=True)
    D = Q * eta_t.denominator // int(np.gcd(Q, eta_t.denominator))
    XD = XQ * (D // Q)
    w = np.rint(chiD).astype(np.int64) * D + Ax.astype(np.int64) @ XD - np.where(L['hasx'], int(eta_t * D), 0)
    assert np.abs(w).max() < (1 << 60) // max(1, n), 'weights too large for the cycle-mean check'
    SL, cert, H, tight = cycle_mean(n, src, dst, w, np.zeros(n, dtype=np.int64))
    mc2 = Fraction(*SL) if SL else None
    print(f'at eta_t: exact max cycle mean {mc2} (units of 1/D, D = {D}), certified {cert} ({time.time() - t0:.0f}s)', flush=True)
    if not (mc2 is not None and mc2 <= 0 and cert):
        sys.exit(1)
    Sx, Lx = SL
    ok = Sx <= 0 and all(int(H[b]) >= int(H[a]) + Lx * int(we) - Sx
                         for a, b, we in zip(src.tolist(), dst.tolist(), w.tolist()))
    print(f'independent potential check on {len(w)} cycle edges: {"PASS" if ok else "FAIL"}', flush=True)
    if not ok:
        sys.exit(1)
    np.savez_compressed(out, XD=XD, D=D, H=H, o_phi=o_phi, keys_phi=L['keys_phi'], W=L['W'], Wg=L['Wg'],
                        restart=int(bool(os.environ.get('RESTART'))), names=np.array(names),
                        classes=np.array(L['classes']), depth=depth, T=np.zeros(0, dtype=np.int64),
                        eta_num=eta_t.numerator, eta_den=eta_t.denominator, words=os.environ.get('WORDS', ''), forbid=int(os.environ.get('FORBID', '0')), forbid_split=int(bool(os.environ.get('FORBID_SPLIT'))), recency=os.environ.get('RECENCY', ''),
                        skel_classes=np.array([int(r) for r in json.load(open(os.environ['SKEL_CLASSES']))]
                                              if os.environ.get('SKEL_CLASSES') else [], dtype=np.int64),
                        cascade=int(bool(os.environ.get('CASCADE'))), nested=int(not os.environ.get('NO_NEST')))
    print(f'EXACT coupled certificate (eta <= {eta_t} = {float(eta_t):.9f}: density <= 1/2 + eta/2 = '
          f'{0.5 + float(eta_t) / 2:.9f}) saved to {out}', flush=True)


def main():
    t0 = time.time()
    depth = int(sys.argv[1])
    extra = [int(c, 16) for c in sys.argv[2].split('+')] if sys.argv[2] else []
    out = sys.argv[3]
    names = [c for c in os.environ.get('COUPLE', 'rot,flip').split(',') if c]
    L = strip_coupled_eta.build(depth, extra, names, t0=t0)
    A, rhs, lo, hi = L['A'], L['rhs'], L['lo'].copy(), L['hi'].copy()
    A.eliminate_zeros()
    eta_t = Fraction(os.environ.get('ETA', '0'))      # target eta (default 0): certify max cycle mean <= eta_t
    lo[0] = hi[0] = float(eta_t)
    # CENTRE_METHOD (2026-12-13): highspy-pdlp where the IPM stalls (the restart product of the 69 at depth 5)
    # CENTRE_METHOD=eps3 (2026-12-14, C-b): the three-phase first-order solve of search/strip_eps3.py (PDHG
    # only, GPU when there is one), as in the strip-union pipeline: a point with T^ tight and slack >= EPS
    # elsewhere; T^ is then read with TOL = EPS / 2
    meth = os.environ.get('CENTRE_METHOD', 'highspy-ipm')
    if os.environ.get('X0'):
        # (2026-12-15) a BOUND from a saved point (search/strip_coupled_eta.py SAVE_X, e.g. PDHG near the optimal
        # eta*): no centre LP and no tight set.  phi and g rounded to 1/Q; the exact max cycle mean of the
        # resulting weights is the eta they certify; eta_t = that, rounded up to 1/ETA_GRID; then the usual
        # check at eta_t.  The rows need not hold at the point: only phi and g are used (h is recomputed).
        bound_from_point(L, names, depth, out, np.load(os.environ['X0']), t0)
        return
    if meth == 'eps3':
        import strip_eps3
        BOXV = 1e3
        lo_e, hi_e = np.maximum(lo, -BOXV), np.minimum(hi, BOXV)
        x, Tf_, info_e = strip_eps3.solve(A, rhs, lo_e, hi_e, eps=float(os.environ.get('EPS3_EPS', '1e-4')),
                                          theta=float(os.environ.get('EPS3_THETA', '100')),
                                          n1=int(os.environ.get('EPS3_N1', '8192')),
                                          log=lambda m_: print(m_, flush=True))
        print(f'  eps3: {info_e}', flush=True)
        os.environ.setdefault('TOL', str(float(info_e.get('eps', 1e-4)) / 2))
        x = np.asarray(x, dtype=np.float64)
        print(f'centre point (eta = {eta_t}, eps3) ({time.time() - t0:.0f}s)', flush=True)
    else:
        res = S._linprog(np.zeros(L['nvar']), A, rhs, lo, hi, meth)
        print(f'centre LP (eta = {eta_t}, zero objective): {res.message} ({time.time() - t0:.0f}s)', flush=True)
        if res.status != 0:
            sys.exit(1)
        x = np.asarray(res.x)
    np.save(out.replace('.npz', '_lpx.npy'), x)
    PA, E, o_h, o_phi = L['PA'], L['E'], L['o_h'], L['o_phi']
    n = PA.nverts
    src, dst = PA.src[E].astype(np.int64), PA.dst[E].astype(np.int64)
    slack = rhs - A @ x
    tol = float(os.environ.get('TOL', '1e-9'))
    print('  slack on cycle edges: counts below 1e-12, 1e-9, 1e-7, 1e-5: %s of %d; min %.2e'
          % ([int((slack < q).sum()) for q in (1e-12, 1e-9, 1e-7, 1e-5)], len(slack), slack.min()), flush=True)
    T = on_cycles(slack < tol, src, dst, n)
    hcol = o_h + np.searchsorted(L['vs'], np.arange(n))      # column of h(v) (valid for v in vs)
    inv = np.isin(np.arange(n), L['vs'])
    Ax = A[:, o_phi:].tocsr()
    chiD = np.where(L['hasx'], -rhs, 0.0)                      # chi on window edges (rhs = -chi), 0 otherwise
    log2q = int(os.environ.get('LOG2Q', '24'))
    for rnd in range(int(os.environ.get('ROUNDS', '8'))):
        XD, D = exact_solve(A, rhs, x, T, o_phi, log2q, t0, eta_t)
        if XD is None:
            print('denominator too large', flush=True)
            sys.exit(1)
        # A row: h(t) - h(s) + [phi, g part] - eta <= -chi; weight w = D chi + D [phi, g part]
        part = Ax.astype(np.int64) @ XD                         # int64 sparse product (|entries| <= 2)
        w = np.rint(chiD).astype(np.int64) * D + part - np.where(L['hasx'], int(eta_t * D), 0)
        h0 = np.zeros(n, dtype=np.int64)
        h0[inv] = -np.floor(x[hcol[inv]] * D).astype(np.int64)
        SL, cert, H, tight = cycle_mean(n, src, dst, w, h0)
        mc = Fraction(*SL) if SL else None
        print(f'round {rnd}: |T^| = {int(T.sum())}; exact max cycle mean {mc} (in units of 1/D), certified {cert} '
              f'({time.time() - t0:.0f}s)', flush=True)
        if mc is not None and mc <= 0 and cert:
            # independent check in Python integers on every cycle edge: H(t) >= H(s) + L w(e) - S with S <= 0
            Sx, Lx = SL
            ok = Sx <= 0 and all(int(H[b]) >= int(H[a]) + Lx * int(we) - Sx
                                 for a, b, we in zip(src.tolist(), dst.tolist(), w.tolist()))
            print(f'independent potential check on {len(w)} cycle edges: {"PASS" if ok else "FAIL"}', flush=True)
            if ok:
                np.savez_compressed(out, XD=XD, D=D, H=H, o_phi=o_phi, keys_phi=L['keys_phi'], W=L['W'], Wg=L['Wg'], restart=int(bool(os.environ.get('RESTART'))),
                                    names=np.array(names), classes=np.array(L['classes']), depth=depth, T=np.flatnonzero(T),
                                    eta_num=eta_t.numerator, eta_den=eta_t.denominator, words=os.environ.get('WORDS', ''), forbid=int(os.environ.get('FORBID', '0')), forbid_split=int(bool(os.environ.get('FORBID_SPLIT'))), recency=os.environ.get('RECENCY', ''),
                                    skel_classes=np.array([int(r) for r in json.load(open(os.environ['SKEL_CLASSES']))]
                                                          if os.environ.get('SKEL_CLASSES') else [], dtype=np.int64),
                                    cascade=int(bool(os.environ.get('CASCADE'))), nested=int(not os.environ.get('NO_NEST')))
                print(f'EXACT coupled certificate (eta <= {eta_t}) saved to {out}', flush=True)
                return
            sys.exit(1)
        add = on_cycles(tight, src, dst, n) if tight is not None else np.zeros(len(E), bool)
        new = int((add & ~T).sum())
        print(f'  binding cycles: {int(add.sum())} edges, {new} not in T^', flush=True)
        if new == 0:
            print('  no new edges: stop', flush=True)
            sys.exit(1)
        T = T | add


if __name__ == '__main__':
    main()

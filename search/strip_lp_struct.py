"""Offline experiments on a folded centre LP dumped by strip_group_cert.py (DUMP_LP=...)  (2026-12-11).

  cr    X.1: colour refinement (coarsest equitable partition, here by multisets of (coefficient,
        colour), which is at least as fine) of the folded LP; rows start coloured by right-hand side,
        columns by bounds.  Reports classes against rows / columns.
  ipm   X.5: solve the folded LP with HIGHS_OPTS (environment) and report the time and the slack
        split on the checked rows; with REF=other.npz (x of a reference solve) compare the tight sets.
usage: python3 search/strip_lp_struct.py cr|ipm LP.npz [OUT_X.npz]"""
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402

M1, M2 = np.uint64(0x9E3779B97F4A7C15), np.uint64(0xBF58476D1CE4E5B9)
PQ = bool(os.environ.get('SERIES_PQ'))


def load(path):
    z = np.load(path)
    mat = lambda p: sp.csr_matrix((z[p + '_data'], z[p + '_indices'], z[p + '_indptr']), shape=tuple(z[p + '_shape']))  # noqa: E731
    return z, mat('Ar'), mat('A'), mat('P')


def mix(a, b):
    with np.errstate(over='ignore'):
        x = a.astype(np.uint64) * M1 + b.astype(np.uint64)
        x ^= x >> np.uint64(31)
        x *= M2
        x ^= x >> np.uint64(29)
    return x


def colour_refine(A, rc, cc):
    """Coarsest-ish equitable partition: iterate row colours <- (row colour, multiset (value, col colour)),
    column colours <- (col colour, multiset (value, row colour))."""
    A = A.tocoo()
    r, c = A.row.astype(np.int64), A.col.astype(np.int64)
    _, vid = np.unique(A.data, return_inverse=True)
    vid = vid.ravel().astype(np.uint64)
    nr, nc = A.shape
    _, rc = np.unique(rc, return_inverse=True)
    _, cc = np.unique(cc, return_inverse=True)
    it = 0
    while True:
        it += 1
        e = mix(vid, cc[c])
        h1 = np.zeros(nr, dtype=np.uint64)
        np.add.at(h1, r, e)
        h2 = np.zeros(nr, dtype=np.uint64)
        np.add.at(h2, r, mix(e, np.uint64(7)))
        _, rc2 = np.unique(np.stack([rc.astype(np.uint64), h1, h2], 1), axis=0, return_inverse=True)
        e = mix(vid, rc2.ravel()[r])
        h1 = np.zeros(nc, dtype=np.uint64)
        np.add.at(h1, c, e)
        h2 = np.zeros(nc, dtype=np.uint64)
        np.add.at(h2, c, mix(e, np.uint64(7)))
        _, cc2 = np.unique(np.stack([cc.astype(np.uint64), h1, h2], 1), axis=0, return_inverse=True)
        rc2, cc2 = rc2.ravel(), cc2.ravel()
        print(f'  round {it}: {rc2.max() + 1} row classes, {cc2.max() + 1} column classes', flush=True)
        if rc2.max() == rc.max() and cc2.max() == cc.max():
            return rc2, cc2
        rc, cc = rc2, cc2


def series_reduce(Ar, rhs, lo, hi, hcol, kmax=2):
    """X.2 series reduction: Fourier-Motzkin elimination of free h columns with exactly one row of
    one sign and at most kmax rows of the other (a product vertex of in- or out-degree one, up to the
    folding).  Rows are A x <= b.  Returns the reduced (A, b), the kept columns, the eliminated
    columns in order with their (row-with-sign-+ , rows-with-sign--) data for lifting, the
    provenance (original rows) of each new row, and rows that became 0 <= 0 (implicit equalities)."""
    Ar = Ar.tocsr()
    rows = [dict(zip(Ar.indices[Ar.indptr[i]:Ar.indptr[i + 1]].tolist(), Ar.data[Ar.indptr[i]:Ar.indptr[i + 1]].tolist()))
            for i in range(Ar.shape[0])]
    b = list(map(float, rhs))
    prov = [(i,) for i in range(len(rows))]
    alive = [True] * len(rows)
    colrows = [set() for _ in range(Ar.shape[1])]
    for i, r in enumerate(rows):
        for j in r:
            colrows[j].add(i)
    free = (lo < hi) & hcol
    elim, zero_rows = [], []
    queue = list(np.flatnonzero(free))
    done = np.zeros(Ar.shape[1], dtype=bool)
    while queue:
        nxt = []
        for j in queue:
            if done[j]:
                continue
            rs = [i for i in colrows[j] if alive[i]]
            pos = [i for i in rs if rows[i][j] > 0]
            neg = [i for i in rs if rows[i][j] < 0]
            if len(pos) == 1 and 1 <= len(neg) <= kmax:
                one, many = pos[0], neg
            elif len(neg) == 1 and 1 <= len(pos) <= kmax:
                one, many = neg[0], pos
            elif PQ and len(pos) == 2 and len(neg) == 2:
                # row-neutral 2 x 2 elimination: done below as two one-sided steps is impossible, so
                # combine every (pos, neg) pair; recorded with all four rows for lifting
                newrows = []
                for p_ in pos:
                    for q_ in neg:
                        f1, fq = abs(rows[q_][j]), abs(rows[p_][j])
                        nr = {}
                        for jj, v in rows[p_].items():
                            nr[jj] = nr.get(jj, 0.0) + f1 * v
                        for jj, v in rows[q_].items():
                            nr[jj] = nr.get(jj, 0.0) + fq * v
                        nr = {jj: v for jj, v in nr.items() if abs(v) > 1e-12}
                        newrows.append((nr, f1 * b[p_] + fq * b[q_], prov[p_] + prov[q_]))
                for nr, nb, pv in newrows:
                    if not nr:
                        zero_rows.append((pv, nb))
                        continue
                    rows.append(nr); b.append(nb); prov.append(pv); alive.append(True)
                    for jj in nr:
                        colrows[jj].add(len(rows) - 1)
                        nxt.append(jj)
                allr = pos + neg
                elim.append((j, allr[0], tuple(allr[1:]), dict(rows[allr[0]]), b[allr[0]], [(dict(rows[q]), b[q]) for q in allr[1:]]))
                for q in allr:
                    alive[q] = False
                done[j] = True
                continue
            else:
                continue
            a1 = rows[one][j]
            data = []
            for q in many:
                aq = rows[q][j]
                f1, fq = abs(aq), abs(a1)        # f1 * row_one + fq * row_q cancels j
                nr = {}
                for jj, v in rows[one].items():
                    nr[jj] = nr.get(jj, 0.0) + f1 * v
                for jj, v in rows[q].items():
                    nr[jj] = nr.get(jj, 0.0) + fq * v
                nr = {jj: v for jj, v in nr.items() if abs(v) > 1e-12}
                nb = f1 * b[one] + fq * b[q]
                data.append((q, f1, fq))
                if not nr:
                    zero_rows.append((prov[one] + prov[q], nb))
                    continue
                rows.append(nr)
                b.append(nb)
                prov.append(prov[one] + prov[q])
                alive.append(True)
                for jj in nr:
                    colrows[jj].add(len(rows) - 1)
                    nxt.append(jj)
            elim.append((j, one, tuple(many), dict(rows[one]), b[one], [(dict(rows[q]), b[q]) for q in many]))
            alive[one] = False
            for q in many:
                alive[q] = False
            done[j] = True
        queue = [j for j in set(nxt) if free[j] and not done[j]]
    keep_rows = [i for i in range(len(rows)) if alive[i]]
    keep_cols = np.flatnonzero(~done)
    cmap = -np.ones(Ar.shape[1], dtype=np.int64)
    cmap[keep_cols] = np.arange(len(keep_cols))
    ii, jj, vv = [], [], []
    for t, i in enumerate(keep_rows):
        for j, v in rows[i].items():
            ii.append(t); jj.append(cmap[j]); vv.append(v)
    R = sp.csr_matrix((vv, (ii, jj)), shape=(len(keep_rows), len(keep_cols)))
    return R, np.array([b[i] for i in keep_rows]), keep_cols, elim, [prov[i] for i in keep_rows], zero_rows


def lift(x_red, keep_cols, elim, ncol, lo, hi):
    """Undo series_reduce: eliminated columns in reverse order, each at the midpoint of its interval
    (a relative-interior point of the reduced LP lifts to one of the original)."""
    x = np.zeros(ncol)
    x[keep_cols] = x_red
    for j, one, many, r1, b1, rq in reversed(elim):
        bounds = []
        for r, bb in [(r1, b1)] + rq:
            a = r[j]
            rest = bb - sum(v * x[jj] for jj, v in r.items() if jj != j)
            bounds.append((a, rest / a))           # a x_j <= rest:  x_j <= rest/a if a > 0, >= if a < 0
        ub = min([v for a, v in bounds if a > 0], default=hi[j])
        lb = max([v for a, v in bounds if a < 0], default=lo[j])
        x[j] = 0.5 * (ub + lb)
    return x


def main(mode, path, out=None):
    t0 = time.time()
    z, Ar, A, P = load(path)
    rhs_r = z['rhs'][z['rep']]
    print(f'folded LP: {Ar.shape[0]} rows, {Ar.shape[1]} columns, {Ar.nnz} nonzeros', flush=True)
    if os.environ.get('BOX'):           # rescale the box of the free columns (X.3 probe)
        B = float(os.environ['BOX'])
        fr = z['lo_r'] < z['hi_r']
        lo_, hi_ = z['lo_r'].copy(), z['hi_r'].copy()
        lo_[fr & (lo_ <= -1e3)], hi_[fr & (hi_ >= 1e3)] = -B, B
        z = dict(z)
        z['lo_r'], z['hi_r'] = lo_, hi_
    if mode == 'cr':
        used = np.zeros(Ar.shape[1], dtype=bool)
        used[Ar.indices] = True
        # drop unused (fixed) columns; colour columns by their bounds
        Au = Ar[:, np.flatnonzero(used)]
        cc0 = np.stack([z['lo_r'][used], z['hi_r'][used]], 1)
        _, cc0 = np.unique(cc0, axis=0, return_inverse=True)
        _, rc0 = np.unique(rhs_r, return_inverse=True)
        rc, cc = colour_refine(Au, rc0.ravel(), cc0.ravel())
        print(f'colour refinement: rows {Au.shape[0]} -> {rc.max() + 1} ({Au.shape[0] / (rc.max() + 1):.3f}x), '
              f'columns {Au.shape[1]} -> {cc.max() + 1} ({Au.shape[1] / (cc.max() + 1):.3f}x) ({time.time() - t0:.0f}s)')
    elif mode == 'series':
        o_h, n = int(z['o_h']), int(z['nverts'])
        Pc = P.tocsc()
        first = np.array([Pc.indices[Pc.indptr[j]] if Pc.indptr[j + 1] > Pc.indptr[j] else -1 for j in range(Pc.shape[1])])
        hcol = (first >= o_h) & (first < o_h + n)
        used = np.zeros(Ar.shape[1], dtype=bool)
        used[Ar.indices] = True
        kmax = int(os.environ.get('KMAX', '2'))
        R, br, kc, elim, prov, zr = series_reduce(Ar, rhs_r, z['lo_r'], z['hi_r'], hcol & used, kmax)
        print(f'series reduction (kmax {kmax}): rows {Ar.shape[0]} -> {R.shape[0]}, columns {int(used.sum())} -> '
              f'{int(used[kc].sum())}, nonzeros {Ar.nnz} -> {R.nnz}; {len(zr)} rows became 0 <= b '
              f'(min b {min([b for _, b in zr], default=0):.3g}) ({time.time() - t0:.0f}s)', flush=True)
        t1 = time.time()
        res = S._linprog(np.zeros(R.shape[1]), R, br, z['lo_r'][kc], z['hi_r'][kc], 'highspy-ipm')
        print(f'reduced IPM: {res.message} in {time.time() - t1:.0f}s', flush=True)
        x = lift(np.asarray(res.x), kc, elim, Ar.shape[1], z['lo_r'], z['hi_r'])
        xf = P @ x
        m = len(z['checked'])
        sl = z['rhs'][:m] - A[:m] @ xf
        ss = sl[z['checked']]
        print('  lifted slack counts below 1e-12, 1e-10, 1e-9, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4: %s of %d; min %.3g'
              % ([int((ss < t).sum()) for t in (1e-12, 1e-10, 1e-9, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4)], len(ss), ss.min()))
        if out:
            np.save(out, sl)
        if os.environ.get('REF'):
            sr = np.load(os.environ['REF'])
            Tr = z['checked'] & (sr < 1e-9)
            for thr in (1e-9, 1e-8, 1e-7, 1e-6, 1e-5):
                Th = z['checked'] & (sl < thr)
                print(f'  thr {thr:g}: |T^| {int(Th.sum())}, missing {int((Tr & ~Th).sum())}, extra {int((Th & ~Tr).sum())}')
            mi = np.flatnonzero(Tr & ~(sl < 1e-9))
            ex = np.flatnonzero(z['checked'] & (sl < 1e-9) & ~Tr)
            print('  missing: ref slack', np.sort(sr[mi])[-5:], 'lifted slack', np.sort(sl[mi])[:5], np.sort(sl[mi])[-5:])
            print('  extra: ref slack', np.sort(sr[ex])[:5], np.sort(sr[ex])[-5:])
    elif mode in ('ipm', 'clarabel'):
        if mode == 'ipm':
            res = S._linprog(np.zeros(Ar.shape[1]), Ar, rhs_r, z['lo_r'], z['hi_r'], 'highspy-ipm')
            x = np.asarray(res.x)
        else:
            # direct-factorization IPM (QDLDL / faer): fixed columns substituted, box as rows
            import clarabel
            lo, hi = z['lo_r'], z['hi_r']
            used = np.zeros(Ar.shape[1], dtype=bool)
            used[Ar.indices] = True
            fr = np.flatnonzero((lo < hi) & used)
            fx = np.flatnonzero(~((lo < hi) & used))
            xfix = np.zeros(Ar.shape[1])
            xfix[fx] = np.where(lo[fx] == hi[fx], lo[fx], 0.0)
            Af = Ar[:, fr]
            bf = rhs_r - Ar[:, fx] @ xfix[fx]
            nf = len(fr)
            I = sp.identity(nf, format='csc')
            Abig = sp.vstack([Af, I, -I]).tocsc()
            bbig = np.r_[bf, hi[fr], -lo[fr]]
            st = clarabel.DefaultSettings()
            st.verbose = bool(os.environ.get('HIGHS_LOG'))
            for kv in filter(None, os.environ.get('CLARABEL_OPTS', '').split(',')):
                k_, v_ = kv.split('=')
                setattr(st, k_, type(getattr(st, k_))(v_) if not isinstance(getattr(st, k_), bool) else v_ == '1')
            sol = clarabel.DefaultSolver(sp.csc_matrix((nf, nf)), np.zeros(nf), Abig, bbig,
                                         [clarabel.NonnegativeConeT(Abig.shape[0])], st).solve()
            x = xfix.copy()
            x[fr] = np.asarray(sol.x)
            res = type('R', (), dict(message=str(sol.status), x=x))()
            print(f'clarabel: {sol.status}, {sol.iterations} iterations, {nf} free columns', flush=True)
        t1 = time.time() - t0
        xf = P @ x
        m = len(z['checked'])
        sl = z['rhs'][:m] - A[:m] @ xf
        ss = sl[z['checked']]
        print(f'{res.message} in {t1:.0f}s; HIGHS_OPTS={os.environ.get("HIGHS_OPTS", "")}')
        print('  slack counts below 1e-12, 1e-10, 1e-9, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4: %s of %d; min %.3g'
              % ([int((ss < t).sum()) for t in (1e-12, 1e-10, 1e-9, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4)], len(ss), ss.min()))
        if out:
            np.save(out, sl)
        if os.environ.get('REF'):
            sr = np.load(os.environ['REF'])
            Tr = z['checked'] & (sr < 1e-9)
            for thr in (1e-9, 1e-8, 1e-7, 1e-6, 1e-5):
                Th = z['checked'] & (sl < thr)
                print(f'  thr {thr:g}: |T^| {int(Th.sum())}, missing {int((Tr & ~Th).sum())}, extra {int((Th & ~Tr).sum())}')


if __name__ == '__main__':
    main(*sys.argv[1:])

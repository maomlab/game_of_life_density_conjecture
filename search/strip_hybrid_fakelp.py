"""Rigorous lower bound on a strip LP's eta from the support of an approximate optimal dual (2026-12-14).

The strip LP (search/strip_coupled_eta.py, uncoupled) is  min eta  s.t.  chi(e) + h(src) - h(dst)
+ phi(k, TOP c) - phi(kk, BOT c) <= eta  on the cycle edges.  Its dual is a fake measure: mu >= 0 on the
edges, a circulation (in = out at every vertex), whose top keys (k, TOP c) and bottom keys (kk, BOT c) have
equal mass, with total mass 1; the dual value sum mu chi is a lower bound on eta for ANY feasible mu.
Here the dual LP is solved restricted to the support of an approximate dual (DUMP_DUAL, e.g. from PDHG),
by HiGHS simplex; the basic solution is then re-solved in exact rationals on its own support (the
equality system restricted to the basic columns) and checked: nonnegative, a circulation, balanced,
mass 1.  Its value is then an exact lower bound on eta (a rigorous fake).

usage: DUMP_DUAL=dual.npz [THRESH=1e-7] [INDUCED=1] [SAVE_X=x.npz | LOAD_X=x.npz] [XTHRESH=0] <env of the producing run> python3 search/strip_hybrid_fakelp.py DEPTH"""
import os
import sys
import time
from fractions import Fraction

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import strips as S  # noqa: E402
import strip_coupled_eta as CE  # noqa: E402

t0 = time.time()
depth = int(sys.argv[1])
z = np.load(os.environ['DUMP_DUAL'])
dual = z['dual'].astype(float)
L = CE.build(depth, [], [], t0=t0)
PA = L['PA']
assert len(dual) == PA.nedges
thr = float(os.environ.get('THRESH', '1e-7'))
E = np.flatnonzero(dual > thr * dual.sum())
if os.environ.get('INDUCED'):
    # every cycle edge of the LP between vertices the support touches (room for an exact circulation)
    Vs = np.zeros(PA.nverts, dtype=bool)
    Vs[PA.src[E]] = Vs[PA.dst[E]] = True
    Ec = np.asarray(L['E'])
    E = Ec[Vs[PA.src[Ec]] & Vs[PA.dst[Ec]]]
TOP, BOT = S._topbot()
src, dst = PA.src[E].astype(np.int64), PA.dst[E].astype(np.int64)
c = PA.c[E].astype(np.int64)
chi = PA.chi[E].astype(np.int64)
assert (chi != 127).all()
tk = PA.k[E].astype(np.int64) * 16 + TOP[c]
bk = PA.kk[E].astype(np.int64) * 16 + BOT[c]
vs, vinv = np.unique(np.r_[src, dst], return_inverse=True)
vsrc, vdst = vinv[:len(E)], vinv[len(E):]
ks, kinv = np.unique(np.r_[tk, bk], return_inverse=True)
ktop, kbot = kinv[:len(E)], kinv[len(E):]
m, nv, nk = len(E), len(vs), len(ks)
cols = np.arange(m)
Acons = sp.csr_matrix((np.r_[np.ones(m), -np.ones(m)], (np.r_[vsrc, vdst], np.r_[cols, cols])), shape=(nv, m))
Abal = sp.csr_matrix((np.r_[np.ones(m), -np.ones(m)], (np.r_[ktop, kbot], np.r_[cols, cols])), shape=(nk, m))
Aeq = sp.vstack([Acons, Abal, sp.csr_matrix(np.ones((1, m)))]).tocsr()
beq = np.r_[np.zeros(nv + nk), 1.0]
print(f'support of the dual: {m} edges (threshold {thr:g}), {nv} vertices, {nk} keys; approximate dual value '
      f'{float(dual[E] @ chi / dual[E].sum()):.9g} (PDHG eta {float(z["eta"]):.9g}) ({time.time() - t0:.0f}s)', flush=True)
if os.environ.get('LOAD_X'):        # a solution saved by SAVE_X (same DUMP_DUAL, THRESH, INDUCED)
    zx = np.load(os.environ['LOAD_X'])
    assert np.array_equal(zx['E'], E)
    x = zx['x']
    print(f'restricted dual LP: loaded {os.environ["LOAD_X"]}; value {float(chi @ x)!r}', flush=True)
else:
    r = linprog(-chi.astype(float), A_eq=Aeq, b_eq=beq, bounds=(0, None), method='highs-ds')
    print(f'restricted dual LP: {r.message.strip()}; value {-r.fun if r.x is not None else None!r} ({time.time() - t0:.0f}s)', flush=True)
    if r.x is None:
        sys.exit(1)
    x = r.x
if os.environ.get('SAVE_X'):
    np.savez_compressed(os.environ['SAVE_X'], E=E, x=x)
B = np.flatnonzero(x > float(os.environ.get('XTHRESH', '0')))   # (all positive columns: a 1e-12 cut can drop needed ones)
print(f'basic support {len(B)} edges', flush=True)
# exact: first try the rationalized float values; else sparse Gaussian elimination over Q on the columns B
Af = Aeq[:, B].tocsr()
Af.eliminate_zeros()        # an edge whose top and bottom keys coincide stores an explicit 0 in its balance row


def check(xq):
    viol = 0
    for i in range(Af.shape[0]):
        lo_, hi_ = Af.indptr[i], Af.indptr[i + 1]
        s_ = sum((int(Af.data[p]) * xq[Af.indices[p]] for p in range(lo_, hi_)), Fraction(0))
        if s_ != Fraction(int(beq[i])):
            viol += 1
    return viol


xq = None
for den in (10 ** 3, 10 ** 6, 10 ** 9):
    cand = [Fraction(float(x[B[j]])).limit_denominator(den) for j in range(len(B))]
    if check(cand) == 0:
        xq = cand
        print(f'rationalized with denominators <= {den}', flush=True)
        break
if xq is None:
    rows = {}
    colrows = {}
    for i in range(Af.shape[0]):
        lo_, hi_ = Af.indptr[i], Af.indptr[i + 1]
        if hi_ > lo_:
            rows[i] = ({int(Af.indices[p]): Fraction(int(Af.data[p])) for p in range(lo_, hi_)}, Fraction(int(beq[i])))
            for j in rows[i][0]:
                colrows.setdefault(j, set()).add(i)
    order = []
    while rows:
        i = min(rows, key=lambda r_: len(rows[r_][0]))
        rw, rhs = rows.pop(i)
        if not rw:
            assert rhs == 0, 'inconsistent restricted system'
            continue
        j0 = min(rw, key=lambda j: len(colrows[j]))
        for j in rw:
            colrows[j].discard(i)
        for i2 in list(colrows[j0]):
            rw2, rhs2 = rows[i2]
            f = rw2[j0] / rw[j0]
            for j, v in rw.items():
                nv = rw2.get(j, 0) - f * v
                if nv:
                    if j not in rw2:
                        colrows[j].add(i2)
                    rw2[j] = nv
                elif j in rw2:
                    del rw2[j]
                    colrows[j].discard(i2)
            rows[i2] = (rw2, rhs2 - f * rhs)
        order.append((j0, rw, rhs))
    val = {}
    for j0, rw, rhs in reversed(order):
        acc = rhs
        for j, v in rw.items():
            if j != j0:
                if j not in val:
                    val[j] = Fraction(float(x[B[j]])).limit_denominator(10 ** 6)
                acc -= v * val[j]
        val[j0] = acc / rw[j0]
    xq = [val.get(j, Fraction(0)) for j in range(len(B))]
    print(f'sparse elimination: {len(order)} pivots of {len(B)} columns ({time.time() - t0:.0f}s)', flush=True)
ok_nonneg = all(v >= 0 for v in xq)
viol = check(xq)
val = sum(Fraction(int(chi[B[j]])) * xq[j] for j in range(len(B)))
print(f'exact fake: nonnegative {ok_nonneg}, equations violated {viol}, value {val} = {float(val):.9g}: '
      f'{"a RIGOROUS lower bound on eta" if ok_nonneg and viol == 0 else "NOT verified"} ({time.time() - t0:.0f}s)', flush=True)

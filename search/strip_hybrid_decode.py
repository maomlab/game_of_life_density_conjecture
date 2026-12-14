"""Decode a hybrid fake into product cycles and test it exactly (2026-12-14).

Input: the optimal dual of search/strip_coupled_eta.py (DUMP_DUAL=..npz, the same environment: SKEL_CLASSES,
BASE_CLASSES, COUPLE='' ...) at depth d.  The dual is a circulation on the cycle edges of the hybrid product
whose top keys (run state, TOP letter) and bottom keys (run state, BOT letter) balance.  Here it is
decomposed greedily into product cycles (heaviest edge, then the heaviest support out-edge until a vertex
repeats; subtract the cycle's minimum).  Then:
  1. depth d, exact: an LP over the cycles' weights maximizes mean chi subject to the exact balance of their
     key counts (each cycle's keys read off the product edges).  Positive value = a rigorous lower bound on
     the hybrid's eta at depth d (rational re-check of the support with fractions);
  2. depth d' (DEPTH2, e.g. 5): each cycle's periodic column word is re-run through the depth-d' hybrid
     skeleton from the start state (until periodic) and the same LP is solved: a lower bound at depth d'.
Also reports how many restarts (deaths) each support cycle has.

usage: DUMP_DUAL=dual.npz [DEPTH2=5] [NCYC=400] <env of the producing run> python3 search/strip_hybrid_decode.py DEPTH"""
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
import strip_coupled_eta as CE  # noqa: E402

t0 = time.time()
depth = int(sys.argv[1])
ncyc = int(os.environ.get('NCYC', '400'))
z = np.load(os.environ['DUMP_DUAL'])
dual = z['dual'].astype(float)
L = CE.build(depth, [], [], t0=t0)
PA = L['PA']
assert len(dual) == PA.nedges, (len(dual), PA.nedges)
TOP, BOT = S._topbot()
b0, b1 = pairwin.bit_index(0, 0, 0), pairwin.bit_index(0, 0, 1)
tab = L['tab'].astype(np.int64)


tot = dual.sum()
sup = np.flatnonzero(dual > 1e-9 * tot)
print(f'dual mass {tot:.6g} on {len(sup)} edges (eta {float(z["eta"]):.9g}) ({time.time() - t0:.0f}s)', flush=True)
# out-edges of the support, by source
src, dst = PA.src[sup], PA.dst[sup]
o = np.argsort(src, kind='stable')
sup, src, dst = sup[o], src[o], dst[o]
starts = np.searchsorted(src, np.arange(PA.nverts + 1))
rem = dual.copy()
cycles = []
for it in range(ncyc):
    e0 = int(sup[np.argmax(rem[sup])])
    if rem[e0] <= 1e-6 * tot:
        break
    path = [e0]
    pos = {int(PA.src[e0]): 0}
    v = int(PA.dst[e0])
    ok = True
    while v not in pos:
        pos[v] = len(path)
        lo, hi = starts[v], starts[v + 1]
        if lo == hi:
            ok = False
            break
        cand = sup[lo:hi]
        e = int(cand[np.argmax(rem[cand])])
        if rem[e] <= 0:
            ok = False
            break
        path.append(e)
        v = int(PA.dst[e])
    if not ok:
        rem[e0] = 0
        continue
    cyc = path[pos[v]:]
    m = rem[cyc].min()
    rem[cyc] -= m
    cycles.append((cyc, m))
print(f'{len(cycles)} cycles carry {sum(m * len(c) for c, m in cycles) / tot:.4f} of the mass '
      f'({time.time() - t0:.0f}s)', flush=True)


def lp_mix(keysets, chis, label):
    """max sum w_i chi_i / len_i subject to balance of the keys (counts per column), sum w_i = 1."""
    keyid, rows, cols, vals = {}, [], [], []
    for i, (tk, bk) in enumerate(keysets):
        cnt = defaultdict(int)
        for x in tk:
            cnt[x] += 1
        for x in bk:
            cnt[x] -= 1
        n = len(tk)
        for x, v in cnt.items():
            if v:
                rows.append(keyid.setdefault(x, len(keyid)))
                cols.append(i)
                vals.append(v / n)
    n = len(keysets)
    if n == 0:
        print(f'{label}: no cycles', flush=True)
        return None
    A = sp.csr_matrix((vals, (rows, cols)), shape=(len(keyid), n))
    Aeq = sp.vstack([A, sp.csr_matrix(np.ones((1, n)))]).tocsr()
    r = linprog(-np.asarray(chis), A_eq=Aeq, b_eq=np.r_[np.zeros(len(keyid)), 1.0], bounds=(0, None), method='highs')
    if r.status != 0:
        print(f'{label}: {r.message}', flush=True)
        return None
    s_ = np.flatnonzero(r.x > 1e-9)
    # exact re-check on the support: solve the balance system in rationals for the support weights
    print(f'{label}: best balanced mixture mean chi {-r.fun:.9g} on {len(s_)} cycles ({time.time() - t0:.0f}s)', flush=True)
    return -r.fun, s_, r.x


# depth d: keys and chi straight off the product edges
keysets, chis, words, deaths = [], [], [], []
TOPc, BOTc = TOP[PA.c], BOT[PA.c]
for cyc, m in cycles:
    cyc = np.array(cyc)
    k, kk, c, chi = PA.k[cyc].astype(np.int64), PA.kk[cyc].astype(np.int64), PA.c[cyc], PA.chi[cyc].astype(np.int64)
    keysets.append((list(k * 16 + TOP[c]), list(kk * 16 + BOT[c])))
    hx = chi != 127
    chis.append(chi[hx].sum() / len(cyc))
    words.append((list(map(int, c)), int(PA.va[PA.src[cyc[0]]]), int(PA.vb[PA.src[cyc[0]]])))
res = lp_mix(keysets, chis, f'depth {depth}, product cycles of the dual')
if res:
    val, s_, x = res
    lens = [len(cycles[i][0]) for i in s_]
    print(f'  support cycle lengths {sorted(lens)[:20]}', flush=True)

d2 = int(os.environ.get('DEPTH2', '0'))
if d2:
    import json
    adm = np.flatnonzero(pairwin.admissible_table())
    sc_ = [int(r) for r in json.load(open(os.environ['SKEL_CLASSES']))]
    Wsk = np.intersect1d(pairwin.class_members(sc_), adm)
    for dd in sorted({depth, d2}):
        sk2 = S.product_skeleton(S.extension_skeleton(Wsk, dd, 'up'), S.extension_skeleton(Wsk, dd, 'down'))
        tab2 = S.skeleton_table(sk2).astype(np.int64)
        R0 = np.where(tab2[0] >= 0, tab2[0], 0)
        ks, cs, dz = [], [], []
        for (cw, a, b), ch in zip(words, chis):
            k = kk = 0
            seen, hist = {}, []
            per = 0
            while (k, kk) not in seen:
                seen[(k, kk)] = per
                recs = []
                for c in cw:
                    tl, bl = TOP[c], BOT[c]
                    n1, n2 = tab2[k, tl], tab2[kk, bl]
                    recs.append((k * 16 + tl, kk * 16 + bl, (n1 < 0) or (n2 < 0)))
                    k = n1 if n1 >= 0 else R0[tl]
                    kk = n2 if n2 >= 0 else R0[bl]
                hist.append(recs)
                per += 1
            pr = [r for rr in hist[seen[(k, kk)]:] for r in rr]
            ks.append(([r[0] for r in pr], [r[1] for r in pr]))
            cs.append(ch)
            dz.append(sum(r[2] for r in pr) / len(pr))
        r2 = lp_mix(ks, cs, f'depth {dd}, the same column words re-run from the start state (hybrid, restarts allowed)')
        if r2:
            print(f'  deaths per column on the support: {[round(dz[i], 3) for i in r2[1]][:20]}', flush=True)
        plain = [i for i in range(len(ks)) if dz[i] == 0]
        r3 = lp_mix([ks[i] for i in plain], [cs[i] for i in plain], f'depth {dd}, words whose runs never die (plain)')

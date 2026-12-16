"""Decode a coupled fake of the strip LP into periodic strips (2026-12-15).

Input: the optimal dual of search/strip_coupled_eta.py (DUMP_DUAL=..npz) with the same environment
(SKEL_CLASSES, BASE_CLASSES, CASCADE, COUPLE=rot,flip) at depth d.  The dual is a circulation on the cycle
edges of the product whose top keys (state, TOP letter) and bottom keys (state, BOT letter) balance and,
through the coupling columns g_rot, g_flip, whose window frequencies are invariant under the quarter turn
and the flip: the fake has the window statistics of a planar configuration.

Steps:
  1. greedy cycle decomposition of the dual (heaviest edge, then the heaviest support out-edge until a
     vertex repeats; subtract the cycle's minimum);
  2. an LP over the cycles' weights: maximize the mean excess chi subject to the key balance, the rot/flip
     invariance of the window frequencies and sum = 1.  Its value is a lower bound on eta at depth d (every
     balanced, invariant mixture of product cycles is a dual-feasible point);
  3. the support cycles printed as strips: the column letters (3 cells x 2 phases), each window's class
     and its set (69 / G minus 69 / outside G), the cycle's mean excess and its windows' sets.

usage: DUMP_DUAL=dual.npz [NCYC=600] [SHOW=12] <env of the producing run> python3 search/strip_cascade_fake_decode.py DEPTH
"""
import json
import os
import sys
import time
from collections import Counter, defaultdict

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
import strip_coupled_eta as CE  # noqa: E402
import strip_cpl  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
t0 = time.time()
depth = int(sys.argv[1])
ncyc = int(os.environ.get('NCYC', '600'))
show = int(os.environ.get('SHOW', '12'))
names = [x for x in os.environ.get('COUPLE', 'rot,flip').split(',') if x]
z = np.load(os.environ['DUMP_DUAL'])
if 'idx' in z.files:          # sparse dump (strip_coupled_eta.py, large products)
    dual = np.zeros(int(z['n']))
    dual[z['idx']] = z['val'].astype(float)
else:
    dual = z['dual'].astype(float)
L = CE.build(depth, [], names, depth, depth, t0)
PA, W = L['PA'], np.asarray(L['W'], dtype=np.int64)
assert len(dual) == PA.nedges, (len(dual), PA.nedges)
TOP, BOT = S._topbot()
lut = strip_cpl.window_lut(W)
cls_of = S.edge_window_classes(PA, W)
s69 = {int(c) for c in json.load(open(os.path.join(ROOT, 'hpc/units/data/S69_classes.json')))}
g134 = {int(c) for c in json.load(open(os.path.join(ROOT, 'hpc/units/data/G134_classes.json')))}


def tag(c):
    return 'S' if c in s69 else ('G' if c in g134 else 'X')     # S: the 69, G: G minus 69, X: outside G


tot = dual.sum()
sup = np.flatnonzero(dual > 1e-9 * tot)
print(f'dual mass {tot:.6g} on {len(sup)} edges (eta {float(z["eta"]):.9g}) ({time.time() - t0:.0f}s)', flush=True)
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
    path, pos, v, ok = [e0], {int(PA.src[e0]): 0}, int(PA.dst[e0]), True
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
    cycles.append((np.array(cyc), m))
print(f'{len(cycles)} cycles carry {sum(m * len(c) for c, m in cycles) / tot:.4f} of the mass '
      f'({time.time() - t0:.0f}s)', flush=True)

# per cycle: key counts, window counts (positions in W), mean chi
rot = pairwin.rot90_table()
flip = S.symmetry_tables(['flip'])[0]
posW = {int(w): i for i, w in enumerate(W.tolist())}
rows, cols, vals = [], [], []
keyid, chis, info = {}, [], []
nW = len(W)
for i, (cyc, m) in enumerate(cycles):
    n = len(cyc)
    k, kk, c = PA.k[cyc].astype(np.int64), PA.kk[cyc].astype(np.int64), PA.c[cyc]
    chi = PA.chi[cyc].astype(np.int64)
    hx = chi != 127
    cnt = defaultdict(float)
    for x in (k * 16 + TOP[c]).tolist():
        cnt[('k', x)] += 1
    for x in (kk * 16 + BOT[c]).tolist():
        cnt[('k', x)] -= 1
    wp = strip_cpl.edge_wpos_lut(PA, lut, cyc)
    for p in wp[wp >= 0].tolist():
        w = int(W[p])
        # invariance: f(w) - f(T w) summed into the row of each window w, for T = rot, flip
        for nm, T in (('r', rot), ('f', flip)):
            cnt[(nm, p)] += 1
            cnt[(nm, posW[int(T[w])])] -= 1
    for x, v in cnt.items():
        if abs(v) > 1e-12:
            rows.append(keyid.setdefault(x, len(keyid)))
            cols.append(i)
            vals.append(v / n)
    chis.append(chi[hx].sum() / n)
    info.append((cyc, wp))
n = len(cycles)
A = sp.csr_matrix((vals, (rows, cols)), shape=(len(keyid), n))
Aeq = sp.vstack([A, sp.csr_matrix(np.ones((1, n)))]).tocsr()
r = linprog(-np.asarray(chis), A_eq=Aeq, b_eq=np.r_[np.zeros(len(keyid)), 1.0], bounds=(0, None),
            method=os.environ.get('MIX_METHOD', 'highs-ipm'))
if r.status == 0:
    xw = r.x
    print(f'depth {depth}: best balanced, rot/flip-invariant mixture of {n} cycles: mean chi {-r.fun:.9g} on '
          f'{int((xw > 1e-9).sum())} cycles (a lower bound on eta) ({time.time() - t0:.0f}s)', flush=True)
else:
    # (approximate) the greedy weights: cycle i carries m_i on each of its edges, so its share of the
    # mixture of columns is m_i * len_i
    xw = np.array([m * len(c) for c, m in cycles])
    xw /= xw.sum()
    imb = np.abs(A @ xw).sum()
    print(f'mixture LP: {r.message}; showing the GREEDY weights instead (approximate: mean chi '
          f'{float(np.dot(xw, chis)):.6f}, total imbalance {imb:.2e})', flush=True)
r = type('R', (), {'x': xw})
s_ = np.flatnonzero(xw > 1e-9)


def letter_rows(c):
    """The column letter c (bit (row + 1) + 3 phase) as rows (top to bottom) of phase-0 and phase-1 cells."""
    out = []
    for t in (0, 1):
        out.append([(c >> ((v + 1) + 3 * t)) & 1 for v in (-1, 0, 1)])   # strips.window_letters' layout
    return out


sets_mass, sets_chi = Counter(), Counter()
for j, i in enumerate(sorted(s_, key=lambda i: -r.x[i])):
    cyc, wp = info[i]
    cl = cls_of[cyc]
    tags = [tag(int(x)) for x in cl if x >= 0]
    chi_c = PA.chi[cyc].astype(np.int64)
    for t_, ch_ in zip(tags, chi_c[cl >= 0].tolist()):
        sets_mass[t_] += r.x[i] / len(cyc)
        sets_chi[t_] += r.x[i] / len(cyc) * ch_
    if j < show:
        c = PA.c[cyc]
        L0 = [letter_rows(int(x)) for x in c]
        print(f'\ncycle {j}: weight {r.x[i]:.4f}, length {len(cyc)}, mean chi {chis[i]:.4f}, windows '
              + ''.join(tags), flush=True)
        for t in (0, 1):
            for v in range(3):
                print(f'  phase {t} row {v - 1:+d}: ' + ''.join('#' if L0[q][t][v] else '.' for q in range(len(c))))
        print('  classes: ' + ' '.join(f'{int(x):05x}' if x >= 0 else '-' for x in cl), flush=True)
tm = sum(sets_mass.values())
print('\nwindow sets on the mixture (share, mean chi of its windows, contribution to the mean): '
      + ', '.join(f'{k} {v / tm:.4f} / {sets_chi[k] / v:+.4f} / {sets_chi[k] / tm:+.5f}'
                  for k, v in sets_mass.most_common()), flush=True)

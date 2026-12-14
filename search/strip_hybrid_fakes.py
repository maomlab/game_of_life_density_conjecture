"""Explicit fakes of the hybrid from short periodic strips (2026-12-14): an exact lower bound on its eta.

The hybrid (search/strip_coupled_eta.py, SKEL_CLASSES; total_restart_skeleton) runs a sector's depth-d
extension skeleton on the top and on the bottom row pair of a strip and restarts a run when it dies.  Its LP
dual is a mixture of product cycles whose top keys (run state, TOP letter) and bottom keys (run state, BOT
letter) have equal frequencies; the mixture's mean chi is a lower bound on eta.  Here the cycles come from
periodic column words: every simple cycle of length <= P of the depth-0 strip graph on the window set (vertex
= the last two column letters, edge = a window).  For each word both runs are simulated from the start state
until they are periodic, and an LP over the words' weights maximizes the mean chi subject to the balance of
the keys.  Words whose runs never die are plain-product cycles; the LP is solved over those alone (a lower
bound for the plain product at depth d) and over all words (for the hybrid).

usage: SKEL_CLASSES=..json [BASE_CLASSES=..json] python3 search/strip_hybrid_fakes.py DEPTH MAXLEN [MAXCYCLES]"""
import json
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

t0 = time.time()
depth, P = int(sys.argv[1]), int(sys.argv[2])
maxcyc = int(sys.argv[3]) if len(sys.argv) > 3 else 2_000_000
adm = np.flatnonzero(pairwin.admissible_table())
skc = [int(r) for r in json.load(open(os.environ['SKEL_CLASSES']))]
bc = json.load(open(os.environ['BASE_CLASSES'])) if os.environ.get('BASE_CLASSES') else skc
bc = bc['S'] if isinstance(bc, dict) else bc
Wsk = np.intersect1d(pairwin.class_members(skc), adm)
W = np.intersect1d(pairwin.class_members(sorted(set(map(int, bc)) | set(skc))), adm)
sk = S.product_skeleton(S.extension_skeleton(Wsk, depth, 'up'), S.extension_skeleton(Wsk, depth, 'down'))
tab = S.skeleton_table(sk).astype(np.int64)
R0 = np.where(tab[0] >= 0, tab[0], 0)
TOP, BOT = S._topbot()
b0, b1 = pairwin.bit_index(0, 0, 0), pairwin.bit_index(0, 0, 1)
nxt = defaultdict(list)                      # (a, b) -> [(c, chi)]
for w_ in map(int, W):
    a, b, c = S.window_letters(w_)
    nxt[(a, b)].append((c, ((w_ >> b0) & 1) + ((w_ >> b1) & 1) - 1))
verts = sorted(set(nxt) | {(b, c) for (a, b), l in nxt.items() for c, _ in l})
vid = {v: i for i, v in enumerate(verts)}
adj = [[(vid[(v[1], c)], c, x) for c, x in nxt.get(v, [])] for v in verts]
print(f'skeleton {len(skc)} classes, read on {len(W)} windows, depth {depth}: K {sk.K}; depth-0 strip graph '
      f'{len(verts)} vertices, {sum(map(len, adj))} edges ({time.time() - t0:.0f}s)', flush=True)

# simple cycles of length <= P, each found once (from its smallest vertex)
words = []
for s0 in range(len(verts)):
    stack = [(s0, iter(adj[s0]))]
    path_c, path_x, onpath = [], [], {s0}
    while stack:
        v, it = stack[-1]
        step = next(it, None)
        if step is None:
            stack.pop()
            if path_c:
                path_c.pop()
                path_x.pop()
            onpath.discard(v)
            continue
        u, c, x = step
        if u == s0:
            words.append((tuple(path_c + [c]), sum(path_x) + x, verts[s0]))
            continue
        if u < s0 or u in onpath or len(path_c) + 1 >= P:
            continue
        onpath.add(u)
        path_c.append(c)
        path_x.append(x)
        stack.append((u, iter(adj[u])))
    if len(words) > maxcyc:
        break
print(f'{len(words)} simple cycles of length <= {P} ({time.time() - t0:.0f}s)', flush=True)


def runs(word, start):
    """Both runs along the periodic word from the start state (letters of the start vertex first); returns the
    periodic part as (top keys, bottom keys, columns, deaths)."""
    a, b = start
    k = kk = 0
    # the vertex cycle (a, b) -> (b, w0) -> ... -> (w[-2], w[-1]) = (a, b): the columns repeat a, b, w0, ..., w[-3]
    cols = [a] if len(word) == 1 else [a, b] + list(word[:-2])
    assert len(cols) == len(word)
    seen = {}
    hist = []
    period = 0
    while True:
        key = (k, kk)
        if key in seen:
            first = seen[key]
            break
        seen[key] = period
        recs = []
        for c in cols:
            tl, bl = TOP[c], BOT[c]
            n1, n2 = tab[k, tl], tab[kk, bl]
            recs.append((k * 16 + tl, kk * 16 + bl, n1 < 0, n2 < 0))
            k = n1 if n1 >= 0 else R0[tl]
            kk = n2 if n2 >= 0 else R0[bl]
        hist.append(recs)
        period += 1
    per = [r for rr in hist[first:] for r in rr]
    return [r[0] for r in per], [r[1] for r in per], len(per), sum(r[2] or r[3] for r in per)


keyid = {}
rows, cols_, vals = [], [], []
chis, lens, dies = [], [], []
for i, (word, xs, start) in enumerate(words):
    tk, bk, L, nd = runs(word, start)
    cnt = defaultdict(int)
    for x in tk:
        cnt[x] += 1
    for x in bk:
        cnt[x] -= 1
    for x, v in cnt.items():
        if v:
            rows.append(keyid.setdefault(x, len(keyid)))
            cols_.append(i)
            vals.append(v / L)
    chis.append(xs / len(word))
    lens.append(L)
    dies.append(nd)
chis, dies = np.array(chis), np.array(dies)
balanced = np.zeros(len(words), dtype=bool)
A = sp.csr_matrix((vals, (rows, cols_)), shape=(len(keyid), len(words)))
balanced = np.asarray(abs(A).sum(axis=0)).ravel() == 0
print(f'runs simulated: {int((dies == 0).sum())} words never die, {int((dies > 0).sum())} die; '
      f'{int(balanced.sum())} balanced alone (max chi among them {chis[balanced].max() if balanced.any() else None}); '
      f'{len(keyid)} unbalanced keys ({time.time() - t0:.0f}s)', flush=True)


def best(mask, label):
    idx = np.flatnonzero(mask)
    if not len(idx):
        print(f'{label}: no words', flush=True)
        return
    Am = A[:, idx]
    Aeq = sp.vstack([Am, sp.csr_matrix(np.ones((1, len(idx))))]).tocsr()
    beq = np.r_[np.zeros(Am.shape[0]), 1.0]
    r = linprog(-chis[idx], A_eq=Aeq, b_eq=beq, bounds=(0, None), method='highs')
    if r.status != 0:
        print(f'{label}: {r.message}', flush=True)
        return
    sup = idx[r.x > 1e-9]
    print(f'{label}: best balanced mixture mean chi {-r.fun:.9g} (eta lower bound) on {len(sup)} words, '
          f'lengths {sorted(len(words[j][0]) for j in sup)[:12]}, deaths per word {[int(dies[j]) for j in sup][:12]} '
          f'({time.time() - t0:.0f}s)', flush=True)
    return r, sup


best(dies == 0, f'plain (runs never die), depth {depth}')
res = best(np.ones(len(words), dtype=bool), f'hybrid (restarts allowed), depth {depth}')
if os.environ.get('DUMP') and res:
    r, sup = res
    idx = np.arange(len(words))
    json.dump([{'word': list(map(int, words[j][0])), 'start': list(map(int, words[j][2])), 'weight': float(r.x[j]),
                'chi': float(chis[j]), 'deaths': int(dies[j])} for j in sup], open(os.environ['DUMP'], 'w'))
    print(f'support saved to {os.environ["DUMP"]}', flush=True)

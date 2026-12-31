"""Splitting the states of a marked table where the dual breaks the flip (search/strip_split.py for 64 letters; 2026-12-27, ROADMAP P.2).

The word of a row pair has the same law in the top pairs and, upside down, in the bottom pairs; phi(state, letter) enforces that for the next letter only.  D(s, g, g') = the part of the
two-step masses that is odd under the flip.  A state k is split by the sign of <sigma, D(s, g, .)> over its entries (s, g), sigma in {-1, 1}^64.  Its flip is split alike; a state that is
its own flip gets two classes that the flip keeps or two that it exchanges (an entry fixed by it is then a third).  States are taken by separated mass per added row, until the rows have
grown by GROW (estimated state by state).

usage: marked_split.py GRAPH_PREFIX TABLE.npz POINT.npz OUT.npz GROW      env KINDS (e.g. 012: split only states of these kinds; all), RANK=gain: states by the
gain sum (sqrt(p+) - sqrt(p-))^2 for each added row instead (p+, p-: how often a class and the next letter are read from above and from below; guidance note of 2026-12-29, eq. 14, ROADMAP G.7)"""
import ctypes
import os
import subprocess
import sys
import tempfile
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG             # noqa: E402
from strip_split import EPS          # noqa: E402

GF = MG.FLIP64


def separate(D, by, own, sign, rounds=12):
    """separate() of search/strip_split.py in C (csrc/marked_separate.c): by = (entries sorted by state, where every state begins); sigma of a state with `own` is made odd (-1) or even (1) under the flip"""
    of, at = (np.ascontiguousarray(a, dtype=np.int64) for a in by)
    D, own, gf = np.ascontiguousarray(D, dtype=np.float64), np.ascontiguousarray(own, dtype=np.uint8), np.ascontiguousarray(GF, dtype=np.int32)
    val, best = np.zeros(len(D)), np.zeros(len(own))
    p = lambda a: ctypes.c_void_p(a.ctypes.data)   # noqa: E731
    assert D.shape[1] == 64 and MG.shared('marked_separate').separate(p(D), p(at), p(of), ctypes.c_int64(len(own)), p(own), sign, p(gf), rounds, p(val), p(best)) == 0
    return val, best


def main():
    pre, ft, fp, out, grow = *sys.argv[1:5], float(sys.argv[5])
    t0 = time.time()
    say = lambda m: print(f'{m} ({time.time() - t0:.0f}s)', flush=True)   # noqa: E731
    Z = np.load(ft)
    tab = Z['tab'].astype(np.int64)
    K = len(tab)
    mu, sparse = MG.multipliers(np.load(fp)), os.path.exists(pre + '.rows')      # sparse: only the rows with a multiplier were made (search/marked_coarsen.py, SPARSE_MERGE=1)
    ne = int(np.fromfile(pre + ('.rows' if sparse else '.meta'), dtype=np.int64)[-1])
    run = lambda *a: subprocess.run([MG.binary('marked_defect'), pre, *a], check=True)   # noqa: E731
    with tempfile.TemporaryDirectory(dir=os.environ.get('EDGES_DIR')) as td:
        fm, fo = os.path.join(td, 'mu'), os.path.join(td, 'm')
        MG.write_lists(fm, *mu)
        run(fm, fo)
        ctx, M = np.fromfile(fo + '.ctx', dtype=np.int64), np.fromfile(fo + '.m', dtype=np.float64).reshape(-1, 64)
    M /= M.sum()
    sv = MG.flip_map(tab)
    assert (sv >= 0).all()
    image = lambda c: sv[c >> 6] * 64 + GF[c & 63]   # noqa: E731
    e = np.union1d(ctx, image(ctx))                          # contexts, closed under the flip
    A = np.zeros((len(e), 64))
    A[np.searchsorted(e, ctx)] = M
    cv = np.searchsorted(e, image(e))
    D = (A - A[cv][:, GF]) / 2
    to = tab.reshape(-1)[e]
    assert (to >= 0).all()
    del M
    one = A.sum(axis=1)
    say(f'{K} states, {len(e)} contexts; flip defect at (state, letter) {np.abs(one - one[cv]).sum() / 2:.5f} (enforced by the LP), with one more column {np.abs(D).sum():.5f}')
    idn = np.arange(K)
    own, orb = sv == idn, np.minimum(sv, idn)
    rep = orb == idn
    sel = np.flatnonzero(rep[to])
    ts = to[sel]

    Ds, by = D[sel], (np.argsort(ts, kind='stable'), np.concatenate([[0], np.cumsum(np.bincount(ts, minlength=K))]))
    xa, va = separate(Ds, by, own, -1)                       # classes kept by the flip of a state that is its own image
    xb, vb = separate(Ds, by, own, 1)                        # classes exchanged by it
    del Ds, by
    useb = own & (vb > va)
    v0 = np.where(useb, vb, va) * np.where(own, 1, 2)
    total = float(v0.sum())
    cand = v0 > 0
    if os.environ.get('KINDS'):                              # KINDS='012': only states of these kinds are split (3 the sea, 2 between, 1 before a mark, 0 next to one): where is a row worth most?
        cand &= np.isin(Z['kind'], [int(x) for x in os.environ['KINDS']])
    if 'kind' in Z.files:                                    # marked_sea.drop_table: where memory is missing
        for q, name in ((3, 'in the sea'), (2, 'between'), (1, 'before a mark'), (0, 'next to a mark')):
            h = Z['kind'] == q
            say(f'  states {name}: {int(h.sum())}; mass {one[h[e >> 6]].sum():.4f}, with one more column {np.abs(D[h[to]]).sum():.5f} of the defect, separable {v0[h].sum():.5f}')
    # the class of every context: representatives first, then the flips; contexts without mass go to class 0
    lab = np.zeros(64 * K, dtype=np.uint8)
    lab[e[sel]] = np.where(useb[ts], np.where(xb > EPS, 1, np.where(xb < -EPS, 0, 2)), np.where(xa > EPS, 1, 0))
    if useb.any():                                           # exchanged classes: every entry without a sign goes by its number, its flip to the other class
        allc = np.flatnonzero((tab.reshape(-1) >= 0) & useb[np.maximum(tab.reshape(-1), 0)])
        im = image(allc)
        signed = np.zeros(64 * K, dtype=bool)
        signed[e[sel][np.abs(xb) > EPS]] = True
        free = ~signed[allc]
        lab[allc[free]] = np.where(allc[free] < im[free], 0, np.where(allc[free] > im[free], 1, 2))
        assert ((lab[allc] == 2) == (allc == im)).all() and (lab[allc] + lab[im] == np.where(allc == im, 4, 1)).all()
    j = e[~rep[to]]
    lab[j] = lab[image(j)]
    with tempfile.TemporaryDirectory(dir=os.environ.get('EDGES_DIR')) as td:
        fl, fo = os.path.join(td, 'lab'), os.path.join(td, 'cost')
        lab.tofile(fl)
        if sparse:                                           # what a split costs is counted on the rows of the graph before the merge
            assert pre.endswith('m')
            subprocess.run([MG.binary('marked_defect'), pre[:-1], fl, fo, 'count', pre + '.map'], check=True)
        else:
            run(fl, fo, 'count')
        cost = np.bincount(orb, np.fromfile(fo, dtype=np.int64), K)
    worth = v0
    if os.environ.get('RANK') == 'gain':
        at = to * 3 + lab[e]                                 # (state, class) of an entry; a state that is its own flip is counted with both of its classes, as in v0
        P, Q = (np.stack([np.bincount(at, X[:, g], 3 * K) for g in range(64)], axis=1) for X in (A, A[cv][:, GF]))
        worth = np.bincount(orb, ((np.sqrt(np.maximum(P, 0)) - np.sqrt(np.maximum(Q, 0))) ** 2).reshape(K, -1).sum(axis=1), K)
        del P, Q
    order = np.argsort(-np.where(cand, worth / (cost + 1e-7 * ne), 0), kind='stable')[:int(cand.sum())]
    cum, cc = np.cumsum(v0[order]) / max(total, 1e-300), np.cumsum(cost[order]) / ne
    for x in (0.05, 0.2, 0.5, 1.0, 2.0):
        m = min(int(np.searchsorted(cc, x)), len(cc) - 1)
        say(f'  rows +{100 * cc[m]:.0f} %: {m + 1} orbits of states, {cum[m]:.3f} of the separable mass {total:.5f}')
    n = max(1, min(len(order), int(np.searchsorted(cc, grow))))
    chosen = np.zeros(K, dtype=bool)
    chosen[order[:n]] = True
    chosen |= chosen[sv]
    if 'sea' in Z.files:
        s = Z['sea'] >= 0
        say(f'splitting {int(chosen.sum())} states, {int((chosen & s).sum())} of them in the sea; {float(v0[order[:n]][s[order[:n]]].sum() / v0[order[:n]].sum()):.3f} of the separated mass is there')
    t1 = np.maximum(tab.reshape(-1), 0)
    lab = np.where(chosen[t1], lab, 0).astype(np.int64).reshape(K, 64)
    # the new table: states (k, class), found from the start
    num = np.full(3 * K, -1, dtype=np.int64)
    num[0], keys, front, rows, nk = 0, [np.array([0])], np.array([0]), [], 1
    while len(front):
        t = tab[front // 3]
        nx = np.where(t >= 0, 3 * t + lab[front // 3], -1)
        rows.append(nx)
        u = np.unique(nx)
        u = u[u >= 0]
        front = u[num[u] < 0]
        num[front] = nk + np.arange(len(front))
        nk += len(front)
        keys.append(front)
    keys, rows = np.concatenate(keys), np.concatenate(rows)
    T, old = np.where(rows >= 0, num[np.maximum(rows, 0)], -1), keys // 3
    assert np.array_equal(np.where(T >= 0, old[np.maximum(T, 0)], -1), tab[old])
    N = dict(tab=T.astype(np.int32), old=old.astype(np.int32), **{f: Z[f][old] for f in Z.files if f not in ('tab', 'old')})
    MG.flip_map(N['tab'])                                    # raises if the symmetry is lost
    MG.check(N)
    np.savez(out + '.tmp.npz', **N)
    os.replace(out + '.tmp.npz', out)
    say(f'{K} -> {len(T)} states')


if __name__ == '__main__':
    main()

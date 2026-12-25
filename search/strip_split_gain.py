"""What each split of search/strip_split.py was worth (2026-12-25).

The old dual mu, lifted to the split automaton, is a stationary chain that breaks only the flip invariance of the split states.
Weak duality with the new primal point (phi, eta_new) gives

    eta_old(mu) - eta_new <= - 2 * sum over entries e = (state, letter), next letters g of  phi(class state of e, g) * D(e, g),

D the flip defect of strip_split.py.  The sum splits over the old states: the gain credited to each split.  Printed: how the
gain and the added rows are distributed, and what predicts the gain.

OUT.npz gets keep = the fewest rows that hold SHARE (0.85) of the gain, for ONLY= of strip_split.py: split generously, solve
roughly, keep what paid, solve again.

usage: python3 search/strip_split_gain.py EDGES_PREFIX CKPT.npz SPLIT.npz CERT_NEW.npz [OUT.npz [SHARE]]"""
import os
import subprocess
import sys
import tempfile

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strip_implicit_lp as L                     # noqa: E402
from strip_marked import letter_perms             # noqa: E402

GS, GF = letter_perms(16)


def main():
    pre, ck, fs, fc = sys.argv[1:5]
    K = int(np.fromfile(pre + '.tab', dtype=np.int32, count=1)[0])
    tab = np.fromfile(pre + '.tab', dtype=np.int32, offset=4).reshape(K, 16).astype(np.int64)
    ne = int(np.fromfile(pre + '.meta', dtype=np.int64)[1])
    z = np.load(fs)
    T, old = z['tab'].astype(np.int64), z['old'].astype(np.int64)
    c = np.load(fc)
    phi = c['phi']
    assert phi.shape == T.shape, 'CERT_NEW is not over SPLIT'
    mu = np.maximum(np.load(ck)['mu'], 0).astype(np.float64)
    ss, sv = L.smap(tab, GS), L.smap(tab, GF)
    orb = np.minimum.reduce([np.arange(K), ss, sv, ss[sv]])
    some = np.zeros(K, dtype=np.int64)                            # one new state over every old one
    some[old] = np.arange(len(T))
    e = np.arange(K * 16)
    s, g = e // 16, e % 16
    to = tab.reshape(-1)
    live = (to >= 0) & (some[s] >= 0)
    new = np.where(live, T[some[s], g], 0)                        # the class state every entry leads to
    nkids = np.bincount(old, minlength=K)
    first = np.full(K, len(T), dtype=np.int64)
    np.minimum.at(first, old, np.arange(len(T)))
    with tempfile.TemporaryDirectory(dir=os.environ.get('EDGES_DIR')) as td:
        fm, fo, fl = os.path.join(td, 'mu'), os.path.join(td, 'm'), os.path.join(td, 'lab')
        (mu / mu.sum()).tofile(fm)
        subprocess.run([L.binary('orbit_defect'), pre, fm, fo], check=True)
        M = np.fromfile(fo, dtype=np.float64).reshape(K * 16, 16)
        lab = np.where(live & (nkids[np.maximum(to, 0)] > 1), np.minimum(new - first[np.maximum(to, 0)], 2), 0)
        rank = np.zeros(len(T), dtype=np.int64)                   # number of a new state among those over the same old one
        o = np.argsort(old, kind='stable')
        rank[o] = np.arange(len(T)) - np.concatenate([[0], np.cumsum(nkids)])[old[o]]
        lab = np.where(live, rank[new], 0)
        assert lab.max() <= 2
        lab.astype(np.uint8).tofile(fl)
        subprocess.run([L.binary('orbit_defect'), pre, fl, fo, 'count'], check=True)
        cost = np.bincount(orb, np.fromfile(fo, dtype=np.int64), K)
    M /= M.sum()
    cs, cv = ss[s] * 16 + GS[g], sv[s] * 16 + GF[g]
    M = (M + M[cs][:, GS]) / 2
    D = (M - M[cv][:, GF]) / 2
    gain_e = -2 * (phi[new] * D).sum(axis=1) * live
    gain = np.bincount(orb[np.maximum(to, 0)], gain_e, K)
    mass = np.bincount(orb[np.maximum(to, 0)], M.sum(axis=1) * live, K)
    base = np.zeros((K, 16))
    np.add.at(base, np.maximum(to, 0)[live], D[live])
    def_ = np.bincount(orb[np.maximum(to, 0)], np.abs(D).sum(axis=1) * live, K)
    sp = np.bincount(orb, nkids > 1, K) > 0
    r = np.flatnonzero(sp & (orb == np.arange(K)))
    print(f'{len(r)} split orbits; gain bound {gain.sum():.6f} (on split states {gain[r].sum():.6f}); dual before {float(np.load(ck)["dual"]):.6f}, primal after {float(c["eta"]):.6f}')
    print(f'rows added one by one: {cost[r].sum() / ne:.3f} of {ne}')
    G, C, V, m = gain[r], cost[r] / ne, def_[r], mass[r]
    o = np.argsort(-G / (C + 1e-7))
    cg, cc = np.cumsum(G[o]) / G.sum(), np.cumsum(C[o]) / C.sum()
    print('best splits by true gain per row: ' + ', '.join(f'{q:.0%} of the gain for {cc[np.searchsorted(cg, q)]:.0%} of the rows' for q in (.5, .7, .8, .9)))
    print(f'splits with no or negative gain: {np.mean(G <= 0):.2f} of them, {C[G <= 0].sum() / C.sum():.2f} of the rows')
    x = G / np.maximum(V, 1e-12)                                  # the size of the potential difference
    print('potential difference (gain / defect) by share of defect: ' + ', '.join(f'{q:.0%}: {np.sort(x)[np.searchsorted(np.cumsum(V[np.argsort(x)]) / V.sum(), q)]:.4f}' for q in (.1, .25, .5, .75, .9)))
    for nm, f in (('defect', V), ('mass', m), ('defect / mass', V / np.maximum(m, 1e-15)), ('defect / rows', V / (C + 1e-7)), ('rows', C)):
        q = np.argsort(f)
        parts = np.array_split(q, 5)
        print(f'  by {nm:14s} (fifths, low to high): potential difference ' + ' '.join(f'{G[p].sum() / V[p].sum():7.4f}' for p in parts) + '   share of gain ' + ' '.join(f'{G[p].sum() / G.sum():5.2f}' for p in parts) + '   of rows ' + ' '.join(f'{C[p].sum() / C.sum():5.2f}' for p in parts))
    if len(sys.argv) > 5:
        share = float(sys.argv[6]) if len(sys.argv) > 6 else 0.85
        n = int(np.searchsorted(cg, share)) + 1
        n = min(n, int((G[o] > 0).sum()))
        got = max(float(np.load(ck)['dual']) - float(c['eta']), 0.0)
        real = got > 0.005 * float(c['eta'])                      # a tie of many fakes: the trial gains nothing and ranks nothing
        kept = np.zeros(len(r), dtype=bool)
        kept[o[:n]] = real
        floor = float(os.environ.get('MINGROW', '0.05'))
        o2 = np.argsort(-np.where(kept, np.inf, V / (C + 1e-7)))
        kept[o2[:int(np.searchsorted(np.cumsum(C[o2]), floor)) + 1]] = True      # at least this growth, by defect per row
        np.savez(sys.argv[5], orbit=r, gain=G, cost=C, defect=V, mass=m, keep=r[kept])
        print(f'keep {int(kept.sum())} orbits: {G[kept].sum() / G.sum():.3f} of the gain, {C[kept].sum() / C.sum():.3f} of the added rows ({C[kept].sum():.4f} of all)' + ('' if real else '; tie: by defect per row'))


if __name__ == '__main__':
    main()

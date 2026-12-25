"""An explicit automaton (SKEL_TABLE, search/strip_split.py) in the form the Lean soundness proof needs (2026-12-25).

The proof (GolDensity/StripAlive.lean, ProdCert) maps every state to a state of D_w^up for the word and one for its vertical
flip.  Tables grown from plain D_w do not carry these two, so this takes the product of the table with D_w^up x D_w^down,
reachable states only, and pulls phi back.  The condition of ProdCert.stOK is checked here for every state and letter: where both
factors go on, the table goes on too; the product also stops where one of them stops, so it rejects exactly what D_w rejects.

usage: python3 search/strip_table_split.py TABLE.npz CERT.npz WIDTH OUT_TABLE.npz OUT_CERT.npz
OUT_TABLE: tab, old (the table's state), up, dn (states of forbid_skeleton(WIDTH, side='up' / 'down')).
OUT_CERT: phi, f, eta, W for search/strip_implicit_cert.py (no h: cold start)."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
from gol_density import strips as S               # noqa: E402
from strip_forbid import forbid_skeleton          # noqa: E402


def main():
    ft, fc, w, ot, oc = sys.argv[1:6]
    T = np.load(ft)['tab'].astype(np.int64)
    U, D = (np.asarray(S.skeleton_table(forbid_skeleton(int(w), side=s))).astype(np.int64) for s in ('up', 'down'))
    print(f'table {len(T)} states, D_{w}^up {len(U)}, D_{w}^down {len(D)}', flush=True)
    nu, nd = len(U), len(D)
    enc = lambda t, u, d: (t * nu + u) * nd + d   # noqa: E731
    keys, frontier = [np.array([0], dtype=np.int64)], np.array([0], dtype=np.int64)
    seen = frontier
    while len(frontier):                                   # breadth first; state 0 stays the start
        t, u, d = frontier // nd // nu, frontier // nd % nu, frontier % nd
        n = np.where((U[u] >= 0) & (D[d] >= 0), 0, -1)
        assert (T[t][n == 0] >= 0).all(), 'the table rejects a word that D_w allows'
        k = enc(T[t], U[u], D[d])[n == 0]
        new = np.setdiff1d(k, seen)
        seen = np.union1d(seen, new)
        if len(new):
            keys.append(new)
        frontier = new
    keys = np.concatenate(keys)
    order = np.argsort(keys)
    t, u, d = keys // nd // nu, keys // nd % nu, keys % nd
    go = (U[u] >= 0) & (D[d] >= 0)
    nx = np.where(go, enc(T[t], U[u], D[d]), -1)
    at = order[np.minimum(np.searchsorted(keys[order], nx), len(keys) - 1)]
    tab = np.where(go, at, -1)
    assert (keys[at][go] == nx[go]).all()
    assert (tab[0] >= -1).all() and t[0] == u[0] == d[0] == 0
    assert (t[tab][go] == T[t][go]).all() and (u[tab][go] == U[u][go]).all() and (d[tab][go] == D[d][go]).all()
    also = int((~go & (T[t] >= 0)).sum())
    print(f'product: {len(keys)} states over {len(np.unique(t))} of the table; {int(go.sum())} steps; the table went on at {also} steps that a factor forbids', flush=True)
    np.savez_compressed(ot, tab=tab.astype(np.int32), old=t.astype(np.int32), up=u.astype(np.int32), dn=d.astype(np.int32), width=int(w))
    z = np.load(fc)
    np.savez(oc, upside_down=True, eta=z['eta'], phi=z['phi'].reshape(-1, 16)[t], f=z['f'], W=z['W'], kkt=z['kkt'], dual=z['dual'])


if __name__ == '__main__':
    main()

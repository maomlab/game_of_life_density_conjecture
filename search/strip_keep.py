"""Which runs of a cascade does the dual use?  (2026-12-25)  Writes the lists of CASCADE_KEEP (the truncated cascade).

The dual of the strip LP sits on few skeleton states: at depth 3 on all windows (unit 238) 99 % of it lies on 0.3 % of the
rows.  A run is a tuple of components, one per depth; its prefixes form a tree, and the mass of a prefix is the mass of
the runs that extend it, so one threshold gives a prefix-closed set.

usage: BASE_CLASSES= SKEL_CLASSES= FORBID= python3 search/strip_keep.py DEPTH EDGES_PREFIX POINT.npz OUT THRESHOLD ...
       (the skeleton variables of the solve; POINT has the row duals 'mu'; writes OUT_<threshold>.npz)
"""
import os
import sys

import numpy as np

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path[:0] = [os.path.join(ROOT, 'src'), os.path.join(ROOT, 'search')]
import strip_implicit_lp as L                                      # noqa: E402
from gol_density import strips as S                                # noqa: E402
import strip_sym as SY                                             # noqa: E402


def state_mass(prefix, mu, K):
    key = np.fromfile(prefix + '.key', dtype=np.uint64)
    deg = np.fromfile(prefix + '.deg', dtype=np.uint8).astype(np.int64)
    e = np.concatenate([[0], np.cumsum(deg)[:-1]])
    v = np.add.reduceat(np.maximum(mu, 0), e)
    m = (1 << 25) - 1
    return (np.bincount((key >> np.uint64(25)).astype(np.int64) & m, v, K) + np.bincount(key.astype(np.int64) & m, v, K)) / (2 * v.sum())


def write_keep(runs, mass, depth, out, thr, log=print):
    """runs: [n, 2 depth] components (u1, d1, u2, d2, ..), mass: per run."""
    d = {}
    for j in range(2, depth + 1):                                  # depth 1 is kept in full
        u, i = np.unique(runs[:, :2 * j], axis=0, return_inverse=True)
        t = np.bincount(i.ravel(), mass)
        d[f'keep_{j}'] = u[t >= thr].astype(np.int32)
        log(f'threshold {thr:g}, depth {j}: {int((t >= thr).sum())} of {len(u)} prefixes, mass {t[t >= thr].sum():.5f}', flush=True)
    np.savez(f'{out}_{thr:g}.npz', **d)


if __name__ == '__main__':
    depth, prefix, point, out = int(sys.argv[1]), *sys.argv[2:5]
    from strip_cascade_skel import cascade_skeleton, cascade_table
    from strip_forbid import forbid_factor
    W = L.read_classes(os.environ['BASE_CLASSES'])
    sk0 = cascade_skeleton(L.read_classes(os.environ['SKEL_CLASSES']), W, depth, nested=True)
    pairs = [np.asarray(p, dtype=np.int64) for p in cascade_table._last_pairs]
    rt = np.asarray(cascade_table._last_runs, dtype=np.int64)
    comp = np.concatenate([pairs[j][rt[:, j]] for j in range(depth)], axis=1)
    sk = S.product_skeleton(sk0, forbid_factor(int(os.environ['FORBID']))) if os.environ.get('FORBID') else sk0
    tab = np.asarray(S.skeleton_table(sk))
    def run_of(i):                                                 # the numbered reject state has no run (and no mass)
        t = sk.states[i]
        if sk is not sk0 and t != S.DEAD:
            t = sk0.states[t[0]]
        return 0 if t == S.DEAD else t
    run = np.array([run_of(i) for i in range(len(tab))], dtype=np.int64)
    mass = state_mass(prefix, np.load(point)['mu'], len(tab))
    # the edges are orbits: average over the generation swap and the flip
    for perm in (SY.swap_pair, SY.flip_pair):
        sig = np.asarray(SY.skeleton_map(tab, [perm(g) for g in range(16)]))
        ok = sig >= 0
        m2 = np.zeros(len(tab))
        np.add.at(m2, np.where(ok, sig, 0), np.where(ok, mass, 0))
        mass = (mass + m2) / 2
    print(f'{len(tab)} states, {len(comp)} runs, mass {mass.sum():.6f}', flush=True)
    for thr in map(float, sys.argv[5:]):
        write_keep(comp[run], mass, depth, out, thr)

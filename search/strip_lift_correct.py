"""[WS] W.4 (2026-12-13): lift and correct [WS conj:local].

An optimal depth-d0 certificate phi0 of the base classes (default the 69, d0 = 3, eta = 1/179) lifts along the
joint run J = E_d1 x E_d0 (product_skeleton of the deeper and the shallower skeleton; pi = the second
coordinate) to an eta0-certificate on the depth-d1 product [WS prop:lift].  Solve

    min sum |delta(j, g)|   s.t.   chi <= h(src) - h(dst) + phi(kk, BOT c) - phi(k, TOP c)  on every cycle edge,
                                   phi = phi0 o pi + delta,  eta = ETA1 (default 0)

and report the support of delta as a share of the (J-state, letter) pairs on cycle edges, how many J-states it
touches, and whether those lie on the lifted support of the depth-d0 fake (the edges of the depth-d0 product
that carry the optimal dual of the d0 LP).  Conjecture: support <= 10 %; stop rule: > 30 %.

usage: [BASE_CLASSES=...] [D0=3] [D1=4] [ETA1=0] python3 search/strip_lift_correct.py"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, os.path.join(ROOT, 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

t0 = time.time()
base = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', os.path.join(ROOT, 'hpc/units/data/S69_classes.json'))))]
D0, D1 = int(os.environ.get('D0', '3')), int(os.environ.get('D1', '4'))
ETA1 = float(os.environ.get('ETA1', '0'))
W = np.intersect1d(pairwin.class_members(base), np.flatnonzero(pairwin.admissible_table()))
TOP, BOT = S._topbot()


def cycle_edges(PA):
    G = sp.csr_matrix((np.ones(PA.nedges), (PA.src, PA.dst)), shape=(PA.nverts, PA.nverts))
    _, lab = connected_components(G, directed=True, connection='strong')
    sz = np.bincount(lab)
    keep = (lab[PA.src] == lab[PA.dst]) & ((sz[lab[PA.src]] > 1) | (PA.src == PA.dst))
    E = np.flatnonzero(keep)
    assert (PA.kind[E] == 0).all()
    return E


def lp_rows(PA, E):
    """the common part: row i reads h(dst) - h(src) - phi(kk, gb) + phi(k, gt) <= -chi (+ eta)"""
    k, kk, c = PA.k[E].astype(np.int64), PA.kk[E].astype(np.int64), PA.c[E]
    gt, gb = TOP[c].astype(np.int64), BOT[c].astype(np.int64)
    vs = np.unique(np.concatenate([PA.src[E], PA.dst[E]]))
    chi = np.where(PA.chi[E] != 127, PA.chi[E], 0).astype(float)
    return k, kk, gt, gb, vs, chi, PA.chi[E] != 127


# ---- 1. the depth-D0 LP: max -eta, phi0 ----
sk0 = S.product_skeleton(S.extension_skeleton(W, D0, 'up'), S.extension_skeleton(W, D0, 'down'))
S.skeleton_table(sk0)
PA0 = S.build_product_arrays(W, sk0)
E0 = cycle_edges(PA0)
k, kk, gt, gb, vs, chi, hasx = lp_rows(PA0, E0)
keys0 = np.unique(np.concatenate([k * 16 + gt, kk * 16 + gb]))
nh = len(vs)
m = len(E0)
r = np.arange(m)
hc = lambda v: 1 + np.searchsorted(vs, v)                          # noqa: E731
pc = lambda a, g: 1 + nh + np.searchsorted(keys0, a * 16 + g)       # noqa: E731
A = sp.csr_matrix((np.concatenate([np.ones(m), -np.ones(m), -np.ones(m), np.ones(m), -np.ones(int(hasx.sum()))]),
                   (np.concatenate([r, r, r, r, r[hasx]]),
                    np.concatenate([hc(PA0.dst[E0]), hc(PA0.src[E0]), pc(kk, gb), pc(k, gt), np.zeros(int(hasx.sum()), dtype=np.int64)]))),
                  shape=(m, 1 + nh + len(keys0)))
cvec = np.zeros(A.shape[1]); cvec[0] = 1.0
bounds = [(None, None)] * A.shape[1]
def lp(c_, A_, b_, bounds_, method):
    lo_ = np.array([-np.inf if a is None else a for a, _ in bounds_], dtype=float)
    hi_ = np.array([np.inf if b is None else b for _, b in bounds_], dtype=float)
    lo_[~np.isfinite(lo_)], hi_[~np.isfinite(hi_)] = -1e6, 1e6
    return S._linprog(c_, A_.tocsr(), b_, lo_, hi_, method)


res0 = lp(cvec, A, -chi, bounds, os.environ.get('METHOD0', 'highspy-ipm'))
eta0 = res0.x[0]
phi0 = np.zeros((sk0.K, 16))
phi0[keys0 // 16, keys0 % 16] = res0.x[1 + nh:]
dual0 = np.abs(res0.ineqlin.marginals)
fake0 = dual0 > 1e-9 * dual0.max()
fake_keys0 = set(np.unique(np.concatenate([k[fake0] * 16 + gt[fake0], kk[fake0] * 16 + gb[fake0]])).tolist())
fake_states0 = set(np.unique(np.concatenate([k[fake0], kk[fake0]])).tolist())
print(f'depth {D0}: K {sk0.K}, {PA0.nverts} vertices, {m} cycle edges, eta {eta0:.9f} (1/{1 / eta0:.2f}); '
      f'phi keys {len(keys0)}; fake support {int(fake0.sum())} edges, {len(fake_keys0)} keys, {len(fake_states0)} states '
      f'({time.time() - t0:.0f}s)', flush=True)

# ---- 2. the joint run J = E_D1 x E_D0 ----
sk1 = S.product_skeleton(S.extension_skeleton(W, D1, 'up'), S.extension_skeleton(W, D1, 'down'))
S.skeleton_table(sk1)
J = S.product_skeleton(sk1, sk0)
S.skeleton_table(J)
pi = np.array([s[1] if s != S.DEAD else -1 for s in J.states], dtype=np.int64)
p1 = np.array([s[0] if s != S.DEAD else -1 for s in J.states], dtype=np.int64)
PA = S.build_product_arrays(W, J)
E = cycle_edges(PA)
k, kk, gt, gb, vs, chi, hasx = lp_rows(PA, E)
print(f'depth {D1}: K {sk1.K}; joint run K {J.K} ({J.K / sk1.K:.3f} x); {PA.nverts} vertices, {len(E)} cycle edges '
      f'({time.time() - t0:.0f}s)', flush=True)
keys = np.unique(np.concatenate([k * 16 + gt, kk * 16 + gb]))
nk, nh, m = len(keys), len(vs), len(E)
r = np.arange(m)
hc = lambda v: np.searchsorted(vs, v)                               # noqa: E731
dp = lambda a, g: nh + np.searchsorted(keys, a * 16 + g)            # noqa: E731
dm = lambda a, g: nh + nk + np.searchsorted(keys, a * 16 + g)       # noqa: E731
# h(dst) - h(src) - d(kk, gb) + d(k, gt) <= -chi + eta1 + phi0(pi kk, gb) - phi0(pi k, gt), d = d+ - d-
A = sp.csr_matrix((np.concatenate([np.ones(m), -np.ones(m), -np.ones(m), np.ones(m), np.ones(m), -np.ones(m)]),
                   (np.concatenate([r] * 6),
                    np.concatenate([hc(PA.dst[E]), hc(PA.src[E]), dp(kk, gb), dm(kk, gb), dp(k, gt), dm(k, gt)]))),
                  shape=(m, nh + 2 * nk))
rhs = -chi + ETA1 * hasx + phi0[pi[kk], gb] - phi0[pi[k], gt]
cvec = np.concatenate([np.zeros(nh), np.ones(2 * nk)])
bounds = [(None, None)] * nh + [(0, None)] * (2 * nk)
res = lp(cvec, A, rhs, bounds, os.environ.get('METHOD', 'highspy-ipm'))
print(f'min |delta|_1 = {float(cvec @ res.x)!r} ({res.message}; {time.time() - t0:.0f}s)', flush=True)
if res.x is None:
    sys.exit(1)
delta = res.x[nh:nh + nk] - res.x[nh + nk:]
tol = 1e-7 * max(1.0, np.abs(delta).max())
sup = np.abs(delta) > tol
sk_, g_ = keys // 16, keys % 16
sup_states = np.unique(sk_[sup])
lifted_fake = np.array([int(pi[a]) * 16 + int(g) in fake_keys0 for a, g in zip(sk_, g_)])
print(f'support of delta: {int(sup.sum())} of {nk} (state, letter) pairs on cycle edges ({100 * sup.mean():.2f} %), '
      f'{len(sup_states)} of {len(np.unique(sk_))} J-states ({100 * len(sup_states) / len(np.unique(sk_)):.2f} %); '
      f'max |delta| {np.abs(delta).max():.4f}', flush=True)
print(f'  pairs over the lifted depth-{D0} fake support: {int(lifted_fake.sum())} of {nk}; of the support: '
      f'{int((sup & lifted_fake).sum())} of {int(sup.sum())} ({100 * (sup & lifted_fake).sum() / max(1, sup.sum()):.1f} %)',
      flush=True)
# distribution of |delta| (the l1 objective may spread mass thinly)
q = np.sort(np.abs(delta[sup]))[::-1]
if len(q):
    cum = np.cumsum(q) / q.sum()
    for frac in (0.5, 0.9, 0.99):
        print(f'  {int(frac * 100)} % of |delta|_1 on {int(np.searchsorted(cum, frac)) + 1} pairs '
              f'({100 * (np.searchsorted(cum, frac) + 1) / nk:.2f} % of all)', flush=True)
out = os.environ.get('OUT')
if out:
    np.savez(out, keys=keys, delta=delta, pi=pi, p1=p1, phi0=phi0, eta0=eta0)

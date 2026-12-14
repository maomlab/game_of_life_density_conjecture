"""Independent check of an exact coupled strip certificate (search/strip_coupled_exact.py; B.3, 2026-12-12).

Shares no LP assembly with the producer: rebuilds the product graph of the certificate's classes at its
depth (strips.build_product_arrays, every step edge, no SCC restriction), recomputes every window code
from the edge letters, and the weight of each step edge directly from the definitions,
    w(e) = D (chi(w) - eta) + phi(k, TOP c) - phi(kk, BOT c) + sum_T [g_T(T w) - g_T(w)]
(chi = 127, no window: w(e) = phi terms only), with T = pairwin.rot90_table and the reflection i -> -i
built here from pairwin.PAIR.  Then integer Bellman-Ford (longest paths from 0, numpy, no warm start)
must reach a fixed point: every cycle has weight <= 0, i.e. every cycle has mean chi <= eta.

usage: [ETA=p/q (when the npz predates eta_num)] python3 search/strip_coupled_check.py CERT.npz [MAX_SWEEPS]"""
import os
import sys
import time
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

t0 = time.time()
z = np.load(sys.argv[1])
maxsw = int(sys.argv[2]) if len(sys.argv) > 2 else 1000000
classes = [int(c) for c in z['classes']]
depth, D = int(z['depth']), int(z['D'])
eta = Fraction(int(z['eta_num']), int(z['eta_den'])) if 'eta_num' in z.files else Fraction(os.environ.get('ETA', '0'))
names = [str(x) for x in z['names']]
XD, keys_phi, Wc = z['XD'].astype(object), z['keys_phi'].astype(np.int64), z['W'].astype(np.int64)
Wg = z['Wg'].astype(np.int64) if 'Wg' in z.files else Wc      # codes carrying g (G_SUPPORT)
assert (eta * D).denominator == 1
W = np.intersect1d(pairwin.class_members(classes), np.flatnonzero(pairwin.admissible_table()))
assert np.array_equal(W, Wc), 'window set differs'
skc = [int(r) for r in z['skel_classes']] if 'skel_classes' in z.files else []
if skc:
    # (2026-12-14) a sector skeleton read on all of W, rebuilt from its definition: the cascade
    # (search/strip_cascade_skel.py, depths 1..depth, nested total restarts) or the total-restart skeleton
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    Wsk = np.intersect1d(pairwin.class_members(skc), np.flatnonzero(pairwin.admissible_table()))
    if int(z['cascade']):
        from strip_cascade_skel import cascade_skeleton
        sk = cascade_skeleton(Wsk, W, depth, nested=bool(int(z['nested'])))
    else:
        from strip_coupled_eta import total_restart_skeleton
        sk = total_restart_skeleton(S.product_skeleton(S.extension_skeleton(Wsk, depth, 'up'),
                                                       S.extension_skeleton(Wsk, depth, 'down')))
    print(f'skeleton: {"cascade" if int(z["cascade"]) else "total restart"} of {len(skc)} classes, depth {depth}', flush=True)
else:
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
if 'words' in z.files and str(z['words']):
    os.environ['WORDS'] = str(z['words'])
    sk = S.with_words_env(sk)
restart = bool(os.environ.get('RESTART')) or ('restart' in z.files and int(z['restart']))
if restart:
    # B.13: the restart-on-death skeleton, rebuilt here independently; restart edges are dropped below
    tab0 = S.skeleton_table(sk)
    Rt = np.where(tab0 >= 0, tab0, tab0[0][None, :])
    sk = S.Skeleton(lambda s_, g: S.DEAD if s_ == S.DEAD or Rt[s_, g] < 0 else int(Rt[s_, g]), 0, 'restart')
S.skeleton_table(sk)
PA = S.build_product_arrays(W, sk)
st = np.flatnonzero(PA.kind == 0)
if restart:
    TOP_, BOT_ = S._topbot()
    ko = np.array([int(x) if x != S.DEAD else -1 for x in sk.states], dtype=np.int64)
    rs = (tab0[ko[PA.k[st]], TOP_[PA.c[st]]] < 0) | (tab0[ko[PA.kk[st]], BOT_[PA.c[st]]] < 0)
    print(f'restart-tolerant check: {int(rs.sum())} restart edges of {len(st)} step edges dropped', flush=True)
    st = st[~rs]
s, t = PA.src[st].astype(np.int64), PA.dst[st].astype(np.int64)
k, kk, c, chi = PA.k[st].astype(np.int64), PA.kk[st].astype(np.int64), PA.c[st].astype(np.int64), PA.chi[st].astype(np.int64)
TOP, BOT = S._topbot()
# window codes from the three column letters (previous two in the vertex, current on the edge)
code = np.full(len(st), -1, dtype=np.int64)
hx = chi != 127
lut = {}
for w_ in map(int, W):
    l, m_, r = S.window_letters(w_)
    lut[(l, m_, r)] = w_
va, vb = PA.va[s], PA.vb[s]
code[hx] = [lut[(int(a), int(b), int(cc))] for a, b, cc in zip(va[hx], vb[hx], c[hx])]
# chi recomputed from the code: stator +1, dead -1, rotor 0 at the centre cell (bit (0, 0, t))
b0, b1 = pairwin.bit_index(0, 0, 0), pairwin.bit_index(0, 0, 1)
cen = ((code[hx] >> b0) & 1) + ((code[hx] >> b1) & 1)
assert np.array_equal(cen - 1, chi[hx]), 'chi does not match the window centre'


def table(name):
    """Permutation of window codes: rot = pairwin.rot90_table; flip = reflection i -> -i of every bit."""
    if name == 'rot':
        return pairwin.rot90_table()
    if name == 'flip':
        idx = {(i, j, tt): pairwin.bit_index(i, j, tt) for (i, j, tt) in pairwin.PAIR}
        out = np.zeros(pairwin.NCODES, dtype=np.int64)
        for (i, j, tt), b in idx.items():
            out |= ((np.arange(pairwin.NCODES, dtype=np.int64) >> b) & 1) << idx[(-i, j, tt)]
        return out
    raise ValueError(name)


nphi = len(keys_phi)
w = np.zeros(len(st), dtype=object)
w[hx] = [int(x) * D - int(eta * D) for x in chi[hx]]


# phi terms (letters absent from keys_phi carry 0: they lie on no cycle of the producer's graph)
def phival(keys):
    i = np.searchsorted(keys_phi, keys)
    i = np.minimum(i, nphi - 1)
    hit = keys_phi[i] == keys
    return np.where(hit, XD[i], 0)
w = w + phival(k * 16 + TOP[c]) - phival(kk * 16 + BOT[c])
for ti, name in enumerate(names):
    T = table(name)
    assert np.isin(T[code[hx]], Wc).all(), 'window set not closed under ' + name
    base = nphi + ti * len(Wg)
    on = hx & np.isin(code, Wg)
    assert np.isin(T[code[on]], Wg).all(), 'g support not closed under ' + name
    g = lambda cd: XD[base + np.searchsorted(Wg, cd)]       # noqa: E731
    w[on] = w[on] + g(T[code[on]]) - g(code[on])
w = np.array([int(x) for x in w], dtype=np.int64)
print(f'{len(classes)} classes, {len(W)} windows, depth {depth}, K {PA.K}, {PA.nverts} vertices, {len(st)} step edges, '
      f'D {D}, eta {eta}, coupling {names} ({time.time() - t0:.0f}s)', flush=True)
h = np.zeros(PA.nverts, dtype=np.int64)
for sweep in range(1, maxsw + 1):
    nh = h.copy()
    np.maximum.at(nh, t, h[s] + w)
    if np.array_equal(nh, h):
        assert (h[s] + w <= h[t]).all()
        print(f'fixed point after {sweep} sweeps: every step edge holds, every cycle has mean chi <= {eta}: CERTIFIED '
              f'({time.time() - t0:.0f}s)', flush=True)
        sys.exit(0)
    h = nh
    if sweep % 1000 == 0:
        print(f'  sweep {sweep}: {int((h[s] + w > h[t]).sum())} violated edges ({time.time() - t0:.0f}s)', flush=True)
print('no fixed point within the sweep limit: NOT certified', flush=True)
sys.exit(1)

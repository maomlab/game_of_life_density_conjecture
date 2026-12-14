"""Fixed-phi test of the hybrid (2026-12-14): does an exact restart-product certificate already certify the
hybrid, i.e. the same skeleton with total restart and the restart edges KEPT?

The hybrid LP on the 69's own windows at depth 5 (10.4M cycle rows) did not converge locally in 8 h (PDLP).
This is the cheap upper bound: keep the certificate's phi (and g, if coupled) fixed, rebuild the hybrid
product (search/strip_coupled_eta.py: total_restart_skeleton; SKEL_CLASSES = the certificate's classes
unless set, read on the certificate's windows or on BASE_CLASSES), weight every step edge exactly as
search/strip_coupled_check.py does, and run integer Bellman-Ford warm-started from the certificate's H.
  - fixed point: the hybrid is certified at the certificate's eta with this phi;
  - otherwise: report the violated edges (restart / non-restart), then walk tight parents from a rising
    vertex to extract one positive cycle: its length, mean chi, number of restarts (top / bottom copy).
Phi keys absent from the certificate carry 0 (they were on no cycle of the restart product).

usage: [SKEL_CLASSES=..json] [BASE_CLASSES=..json] python3 search/strip_hybrid_fixcheck.py CERT.npz [MAX_SWEEPS]"""
import json
import os
import sys
import time
from fractions import Fraction

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
from strip_coupled_eta import restart_skeleton, total_restart_skeleton  # noqa: E402

t0 = time.time()
z = np.load(sys.argv[1])
maxsw = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
classes = [int(c) for c in z['classes']]
depth, D = int(z['depth']), int(z['D'])
eta = Fraction(int(z['eta_num']), int(z['eta_den']))
names = [str(x) for x in z['names']]
XD, keys_phi = z['XD'].astype(np.int64), z['keys_phi'].astype(np.int64)
Wc = z['W'].astype(np.int64)
Wg = z['Wg'].astype(np.int64) if 'Wg' in z.files else Wc
adm = np.flatnonzero(pairwin.admissible_table())
skc = [int(r) for r in json.load(open(os.environ['SKEL_CLASSES']))] if os.environ.get('SKEL_CLASSES') else classes
basec = [int(r) for r in json.load(open(os.environ['BASE_CLASSES']))] if os.environ.get('BASE_CLASSES') else classes
Wsk = np.intersect1d(pairwin.class_members(skc), adm)
W = np.intersect1d(pairwin.class_members(sorted(set(basec) | set(classes))), adm)
plain = S.product_skeleton(S.extension_skeleton(Wsk, depth, 'up'), S.extension_skeleton(Wsk, depth, 'down'))
cert_sk = restart_skeleton(plain)
S.skeleton_table(cert_sk)
sk = total_restart_skeleton(plain)
tab0 = sk.orig_tab
S.skeleton_table(sk)
# phi keys of the certificate are (restart-skeleton index)*16 + letter; re-key them by original state
ci = np.array([int(x) for x in cert_sk.states], dtype=np.int64)
korig_cert = ci[keys_phi // 16]
okeys = korig_cert * 16 + keys_phi % 16
order = np.argsort(okeys)
okeys, oval = okeys[order], XD[:len(keys_phi)][order]
ko = np.array([int(x) for x in sk.states], dtype=np.int64)
same = len(cert_sk.states) == len(sk.states) and all(a == b for a, b in zip(cert_sk.states, sk.states))
PA = S.build_product_arrays(W, sk)
st = np.flatnonzero(PA.kind == 0)
TOP, BOT = S._topbot()
s, t = PA.src[st].astype(np.int64), PA.dst[st].astype(np.int64)
k, kk, c, chi = PA.k[st].astype(np.int64), PA.kk[st].astype(np.int64), PA.c[st].astype(np.int64), PA.chi[st].astype(np.int64)
rtop = tab0[ko[k], TOP[c]] < 0
rbot = tab0[ko[kk], BOT[c]] < 0
print(f'hybrid: skeleton of {len(skc)} classes, read on {len(W)} windows, depth {depth}: K {sk.K}, {PA.nverts} vertices, '
      f'{len(st)} step edges, {int((rtop | rbot).sum())} restart edges (top {int(rtop.sum())}, bottom {int(rbot.sum())}); '
      f'state numbering shared with the certificate: {same} ({time.time() - t0:.0f}s)', flush=True)
# SCC restriction
G = sp.csr_matrix((np.ones(len(st)), (s, t)), shape=(PA.nverts, PA.nverts))
_, lab = connected_components(G, directed=True, connection='strong')
sz = np.bincount(lab)
on = (lab[s] == lab[t]) & ((sz[lab[s]] > 1) | (s == t))
print(f'  {int(on.sum())} step edges on cycles, {int((on & (rtop | rbot)).sum())} of them restart edges', flush=True)
s, t, k, kk, c, chi, rtop, rbot = (a[on] for a in (s, t, k, kk, c, chi, rtop, rbot))
code = np.full(len(s), -1, dtype=np.int64)
hx = chi != 127
lut = {}
for w_ in map(int, W):
    lut[S.window_letters(w_)] = w_
va, vb = PA.va[s], PA.vb[s]
code[hx] = [lut[(int(a), int(b), int(cc))] for a, b, cc in zip(va[hx], vb[hx], c[hx])]


def phival(keys):
    i = np.minimum(np.searchsorted(okeys, keys), len(okeys) - 1)
    return np.where(okeys[i] == keys, oval[i], 0)


w = np.zeros(len(s), dtype=np.int64)
w[hx] = chi[hx] * D - int(eta * D)
w += phival(ko[k] * 16 + TOP[c]) - phival(ko[kk] * 16 + BOT[c])
if names:
    raise NotImplementedError('coupled certificates: not yet (the restart-product certificates are uncoupled)')
# Bellman-Ford with edges grouped by destination (reduceat), warm start from the certificate's H
o = np.argsort(t, kind='stable')
s, t, w, rtop, rbot, chi = s[o], t[o], w[o], rtop[o], rbot[o], chi[o]
ut, start = np.unique(t, return_index=True)
h = z['H'].astype(np.int64).copy() if (same and len(z['H']) == PA.nverts) else np.zeros(PA.nverts, dtype=np.int64)
viol = h[s] + w > h[t]
print(f'  warm start ({"certificate H" if same else "zero"}): {int(viol.sum())} violated edges, '
      f'{int((viol & (rtop | rbot)).sum())} of them restart edges ({time.time() - t0:.0f}s)', flush=True)
for sweep in range(1, maxsw + 1):
    m = np.maximum.reduceat(h[s] + w, start)
    nh = h.copy()
    nh[ut] = np.maximum(h[ut], m)
    if np.array_equal(nh, h):
        print(f'fixed point after {sweep} sweeps: the hybrid is CERTIFIED at eta {eta} with the fixed phi '
              f'({time.time() - t0:.0f}s)', flush=True)
        sys.exit(0)
    rising = np.flatnonzero(nh != h)
    h = nh
    if sweep % 200 == 0:
        print(f'  sweep {sweep}: {len(rising)} rising vertices ({time.time() - t0:.0f}s)', flush=True)
print(f'no fixed point within {maxsw} sweeps: {len(rising)} vertices still rising; extracting a positive cycle', flush=True)
# tight parent of each vertex: an in-edge attaining the max of h[s] + w
val = h[s] + w
best = np.zeros(PA.nverts, dtype=np.int64) - 1
oo = np.lexsort((val, t))
tt = t[oo]
lastpos = np.flatnonzero(np.r_[tt[1:] != tt[:-1], True])
best[tt[lastpos]] = oo[lastpos]
v = int(rising[np.argmax(h[rising])])
seen = {}
path = []
while v not in seen:
    seen[v] = len(path)
    e = int(best[v])
    path.append(e)
    v = int(s[e])
cyc = path[seen[v]:]
L = len(cyc)
wc = int(w[cyc].sum())
chis = chi[cyc]
nx = int((chis != 127).sum())
print(f'positive cycle: length {L}, {nx} windows, weight {wc} (mean {wc / L / D:+.6g} per column), '
      f'mean chi {chis[chis != 127].mean() if nx else float("nan"):+.6g}, restarts top {int(rtop[cyc].sum())}, '
      f'bottom {int(rbot[cyc].sum())} ({time.time() - t0:.0f}s)', flush=True)
out = os.environ.get('DUMP')
if out:
    np.savez(out, cyc=np.array(cyc), s=s[cyc], t=t[cyc], w=w[cyc], chi=chis, rtop=rtop[cyc], rbot=rbot[cyc],
             va=PA.va[s[cyc]], vb=PA.vb[s[cyc]])
    print(f'cycle saved to {out}', flush=True)
sys.exit(1)

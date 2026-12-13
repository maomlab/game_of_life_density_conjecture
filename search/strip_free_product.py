"""B.13 (2026-12-13): the cyclic part of the free product.  After a cut (a dropped window in the center row)
both canonical runs continue, so the joint state after it can be any pair of a top state and a bottom
state that occur with the same column letters.  Closure: start from the cycle vertices (b, c, k, kk) of the
restart-on-death product, mix (b, c, k, .) with (b, c, ., kk), expand by genuine edges (window in W, both
runs alive, no restart), take strongly connected components, repeat until no new cycle vertex appears.

usage: python3 search/strip_free_product.py DEPTH [EXTRA_HEX ...]"""
import json
import os
import sys
import time
from collections import defaultdict

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, os.path.join(ROOT, 'src'))
from gol_density import pairwin, strips as S  # noqa: E402

t0 = time.time()
depth = int(sys.argv[1])
extra = [int(x, 16) for x in sys.argv[2:]]
base = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json'))))]
classes = base + [c for c in extra if c not in base]
W = np.intersect1d(pairwin.class_members(classes), np.flatnonzero(pairwin.admissible_table()))
sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
tab = S.skeleton_table(sk).astype(np.int64)
K = tab.shape[0]
TOP, BOT = S._topbot()
CHI = np.array([S.chi_of_letter(d) for d in range(64)])
WL = np.zeros(1 << 18, dtype=bool)
for w in map(int, W):
    l, m, r = S.window_letters(w)
    WL[(l << 12) | (m << 6) | r] = True
nxt = defaultdict(list)                     # (b, c) -> letters d with window (b, c, d)
for key in np.flatnonzero(WL):
    nxt[(key >> 12, (key >> 6) & 63)].append(key & 63)
R = np.where(tab >= 0, tab, tab[0][None, :])


def enc(b, c, k, kk):
    return ((b * 64 + c) * K + k) * K + kk


def closure(seeds):
    """Genuine-edge graph reachable from the seeds; returns vertex codes and edges."""
    idx, order, src, dst, chi = {}, [], [], [], []
    for v in seeds:
        if v not in idx:
            idx[v] = len(order)
            order.append(v)
    i = 0
    while i < len(order):
        v = order[i]
        bc, kk = divmod(v, K)
        bc, k = divmod(bc, K)
        b, c = divmod(bc, 64)
        for d in nxt.get((b, c), ()):
            k2, kk2 = tab[k, TOP[d]], tab[kk, BOT[d]]
            if k2 < 0 or kk2 < 0:
                continue
            u = enc(c, d, int(k2), int(kk2))
            j = idx.get(u)
            if j is None:
                j = len(order)
                idx[u] = j
                order.append(u)
            src.append(i)
            dst.append(j)
            chi.append(CHI[c])
        i += 1
        if len(order) > 4e7:
            raise SystemExit('too large')
    return np.array(order, dtype=np.int64), np.array(src), np.array(dst), np.array(chi)


def cyclic(order, src, dst):
    n = len(order)
    _, lab = connected_components(sp.csr_matrix((np.ones(len(src)), (src, dst)), shape=(n, n)), directed=True, connection='strong')
    sz = np.bincount(lab)
    on = (lab[src] == lab[dst]) & ((sz[lab[src]] > 1) | (src == dst))
    return on


# plain product cycle vertices as the first seeds
PA = S.build_product_arrays(W, sk)
st = np.flatnonzero((PA.kind == 0) & (PA.chi != 127))
seeds = set()
for s_ in np.unique(PA.src[st]):
    if PA.vtype[s_] == 4:
        seeds.add(enc(int(PA.va[s_]), int(PA.vb[s_]), int(PA.vk[s_]), int(PA.vkk[s_])))
print(f'{len(classes)} classes, depth {depth}: K {K}; {len(seeds)} plain product vertices ({time.time() - t0:.0f}s)', flush=True)
prev = -1
for rnd in range(20):
    order, src, dst, chi = closure(sorted(seeds))
    on = cyclic(order, src, dst)
    cv = np.unique(np.concatenate([src[on], dst[on]]))
    print(f'round {rnd}: {len(order)} vertices, {len(src)} edges, {int(on.sum())} cycle edges on {len(cv)} vertices ({time.time() - t0:.0f}s)', flush=True)
    if int(on.sum()) == prev:
        break
    prev = int(on.sum())
    # mix: (b, c, k, .) x (b, c, ., kk) over the cycle vertices, and every vertex reached (cuts can occur anywhere)
    tops, bots = defaultdict(set), defaultdict(set)
    for v in order[cv].tolist():
        bc, kk = divmod(v, K)
        bc, k = divmod(bc, K)
        tops[bc].add(k)
        bots[bc].add(kk)
    seeds = set(order[cv].tolist())
    for bc in tops:
        for k in tops[bc]:
            for kk in bots[bc]:
                seeds.add(bc * K * K + k * K + kk)
    print(f'  mixed seeds: {len(seeds)}', flush=True)

if os.environ.get('CLASSES_ON_CYCLES'):
    # (2026-12-13) the window classes read by cycle edges of the free product, against the plain product
    on = cyclic(order, src, dst)
    v_bc = order // (K * K)
    b_, c_ = np.divmod(v_bc, 64)
    d_ = (order[dst[on]] // (K * K)) % 64
    key = (b_[src[on]] << 12) | (c_[src[on]] << 6) | d_
    canon = pairwin.canon_table()
    lut = {}
    for w in map(int, W):
        l, m, r = S.window_letters(w)
        lut[(l << 12) | (m << 6) | r] = int(canon[w])
    free_cls = {lut[int(k)] for k in np.unique(key)}
    stp = np.flatnonzero((PA.kind == 0) & (PA.chi != 127))
    n_ = PA.nverts
    _, lab = connected_components(sp.csr_matrix((np.ones(len(stp)), (PA.src[stp], PA.dst[stp])), shape=(n_, n_)), directed=True, connection='strong')
    szp = np.bincount(lab)
    onp = (lab[PA.src[stp]] == lab[PA.dst[stp]]) & ((szp[lab[PA.src[stp]]] > 1) | (PA.src[stp] == PA.dst[stp]))
    st2 = stp[onp]
    keyp = (PA.va[PA.src[st2]].astype(np.int64) << 12) | (PA.vb[PA.src[st2]].astype(np.int64) << 6) | PA.c[st2].astype(np.int64)
    plain_cls = {lut[int(k)] for k in np.unique(keyp)}
    allc = set(int(canon[w]) for w in map(int, W))
    print(f'classes on cycles: plain {len(plain_cls)}, free {len(free_cls)} of {len(allc)}; free - plain: '
          f'{sorted("%05x" % c for c in free_cls - plain_cls)}; plain - free: {sorted("%05x" % c for c in plain_cls - free_cls)}', flush=True)

if os.environ.get('LP'):
    # the strip LP on the free product: hand its arrays to strip_coupled_eta.build
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import strip_coupled_eta as CE
    on = cyclic(order, src, dst)
    keep = np.flatnonzero(on)
    v_bc, v_kk = np.divmod(order, K)
    v_bc, v_k = np.divmod(v_bc, K)
    v_c = v_bc % 64
    from types import SimpleNamespace
    d_letter = v_c[dst[keep]]
    PA = SimpleNamespace(nverts=len(order), src=src[keep].astype(np.int64), dst=dst[keep].astype(np.int64),
                         kind=np.zeros(len(keep), dtype=np.int8), k=v_k[src[keep]], kk=v_kk[src[keep]],
                         c=d_letter.astype(np.uint8), chi=chi[keep].astype(np.int8), K=K,
                         vtype=np.full(len(order), 4, dtype=np.int8))
    PA.nedges = len(keep)
    CE.S.build_product_arrays = lambda W_, sk_: PA
    names = [x for x in os.environ.get('COUPLE', '').split(',') if x]
    L = CE.build(depth, extra, names, t0=time.time())
    res = CE.S._linprog(np.r_[1.0, np.zeros(L['nvar'] - 1)], L['A'], L['rhs'], L['lo'], L['hi'], os.environ.get('METHOD', 'highspy-ipm'))
    print(f'free product: eta = {res.x[0] if res.x is not None else None!r} ({res.message}; {time.time() - t0:.0f}s)', flush=True)

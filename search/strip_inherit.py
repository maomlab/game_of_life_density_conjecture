"""Test of [ST] conj:inherit (roadmap X.4, 2026-12-10): is the tight set of a certified union U' the
image of the tight set of a certified sub-union U along the joint run, plus edges that read windows of
the new classes (and their G-orbits)?

Both unions at depth 4 (up x down, no word factor).  A product vertex is (vtype, a, b, k, kk); an edge
of U' maps to the edges of U with the same (vtype, a, b, column letter, kind) whose states k, kk are
partners of the U' states along the joint run (all live partners).  Reports |T(U')|, how much of it the
image of T(U) covers, and how the rest splits into edges reading new windows and the others.

usage: python3 search/strip_inherit.py BASE_CLASSES.json BASE_EXACT.npz NEW_CLASSES.json NEW_EXACT.npz [OUT.npz]"""
import collections
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

t0 = time.time()


def log(msg):
    print(f'[{time.time() - t0:7.0f}s] {msg}', flush=True)


def build(classes, words=''):
    adm = np.flatnonzero(pairwin.admissible_table())
    W = np.intersect1d(pairwin.class_members(classes), adm)
    sk = S.product_skeleton(S.extension_skeleton(W, 4, 'up'), S.extension_skeleton(W, 4, 'down'))
    if words:                    # (WORDS of the environment is not read here)
        sk = S.product_skeleton(sk, S.word_skeleton([tuple(int(ch, 16) for ch in w) for w in words.split(',')]))
    T = S.skeleton_table(sk)
    PA = S.build_product_arrays(W, sk)
    return W, T, PA


def edge_key(PA, e, k, kk):
    """uint64 key of (vtype, a, b, column letter, kind) of the source and edge, and the states (k, kk);
    hashed, so any K works (a collision only perturbs a seed, never a certificate)"""
    s = PA.src[e]
    st = ((PA.vtype[s].astype(np.uint64) << np.uint64(19)) | (PA.va[s].astype(np.uint64) << np.uint64(13))
          | (PA.vb[s].astype(np.uint64) << np.uint64(7)) | (PA.c[e].astype(np.uint64) << np.uint64(1))
          | PA.kind[e].astype(np.uint64))
    with np.errstate(over='ignore'):
        return (st * np.uint64(0x9E3779B97F4A7C15)) ^ (k.astype(np.uint64) << np.uint64(32)) ^ kk.astype(np.uint64) \
            ^ (k.astype(np.uint64) * np.uint64(0xC2B2AE3D27D4EB4F))


def partners(Tn, Tb):
    """live partners in the base skeleton of each state of the new one, along the joint run"""
    rel = collections.defaultdict(set)
    seen, stack = {(0, 0)}, [(0, 0)]
    while stack:
        a, b = stack.pop()
        rel[a].add(b)
        for g in range(16):
            na = int(Tn[a, g])
            if na < 0:
                continue
            nb = int(Tb[b, g]) if b >= 0 else -1
            if (na, nb) not in seen:
                seen.add((na, nb))
                stack.append((na, nb))
    return [sorted(b for b in rel.get(a, ()) if b >= 0) for a in range(Tn.shape[0])]


def image(PAb, Tset_b, PAn, part):
    """(img, mapped): new edges with a base counterpart in T(base), and with any base counterpart"""
    npart = np.array([len(p) for p in part])
    keys_b = edge_key(PAb, np.arange(PAb.nedges), PAb.vk[PAb.src], PAb.vkk[PAb.src])
    inT_b = np.zeros(PAb.nedges, dtype=bool)
    inT_b[Tset_b] = True
    order = np.argsort(keys_b)
    ks, ts = keys_b[order], inT_b[order]
    m = PAn.nedges
    img = np.zeros(m, dtype=bool)
    mapped = np.zeros(m, dtype=bool)
    vk, vkk = PAn.vk[PAn.src], PAn.vkk[PAn.src]
    # expand the partner pairs of every edge explicitly: (edge, p, q) for p a partner of vk, q of vkk
    off = np.zeros(len(part) + 1, dtype=np.int64)
    off[1:] = np.cumsum(npart)
    flat = np.array([b for p in part for b in p], dtype=np.int64)
    cnt = npart[vk].astype(np.int64) * npart[vkk]
    log(f'partner pairs to look up: {int(cnt.sum())}')
    for lo_ in range(0, m, 1 << 20):
        e = np.arange(lo_, min(m, lo_ + (1 << 20)))
        c_ = cnt[e]
        ee = np.repeat(e, c_)
        r = np.arange(len(ee)) - np.repeat(np.cumsum(c_) - c_, c_)    # rank within the edge's pairs
        nq = npart[vkk[ee]]
        p = flat[off[vk[ee]] + r // nq]
        q = flat[off[vkk[ee]] + r % nq]
        key = edge_key(PAn, ee, p, q)
        pos = np.minimum(np.searchsorted(ks, key), len(ks) - 1)
        hit = ks[pos] == key
        mapped[ee[hit]] = True
        img[ee[hit & ts[pos]]] = True
    return img, mapped


def main():
    bc, bx, nc, nx = sys.argv[1:5]
    Wb, Tb, PAb = build([int(r) for r in json.load(open(bc))])
    log(f'base: {len(Wb)} windows, K {PAb.K}, {PAb.nedges} edges')
    Wn, Tn, PAn = build([int(r) for r in json.load(open(nc))])
    log(f'new: {len(Wn)} windows, K {PAn.K}, {PAn.nedges} edges')
    Tset_b = np.load(bx)['T']
    Tset_n = np.load(nx)['T']
    part = partners(Tn, Tb)
    npart = np.array([len(p) for p in part])
    log(f'partners: {int((npart == 0).sum())} new states with none, {int((npart == 1).sum())} with one, '
        f'max {npart.max()}')
    img, mapped = image(PAb, Tset_b, PAn, part)
    m = PAn.nedges
    inT_n = np.zeros(m, dtype=bool)
    inT_n[Tset_n] = True
    # windows read by an edge: (a, b, c) of the source letters and the column
    wl = np.zeros(1 << 18, dtype=np.int8)
    newset = np.setdiff1d(Wn, Wb)
    for code in map(int, Wn):
        l_, m_, r_ = S.window_letters(code)
        wl[(l_ << 12) | (m_ << 6) | r_] = 1
    for code in map(int, newset):
        l_, m_, r_ = S.window_letters(code)
        wl[(l_ << 12) | (m_ << 6) | r_] = 2
    s = PAn.src
    reads_new = wl[(PAn.va[s].astype(np.int64) << 12) | (PAn.vb[s].astype(np.int64) << 6) | PAn.c] == 2
    step = PAn.kind == 0
    log(f'edges of the new union: {m}; mapped to a base edge {int(mapped.sum())}; reading a new window {int(reads_new.sum())}')
    log(f'|T(new)| {int(inT_n.sum())}; |image of T(base)| {int(img.sum())}; '
        f'T(new) in image {int((inT_n & img).sum())}; image not in T(new) {int((img & ~inT_n).sum())}')
    rest = inT_n & ~img
    log(f'T(new) outside the image: {int(rest.sum())}: reading a new window {int((rest & reads_new).sum())}, '
        f'unmapped {int((rest & ~mapped).sum())}, mapped to a slack base edge {int((rest & mapped & ~reads_new).sum())}')
    if len(sys.argv) > 5:
        np.savez_compressed(sys.argv[5], img=np.flatnonzero(img), inT=np.flatnonzero(inT_n),
                            reads_new=np.flatnonzero(reads_new), mapped=np.flatnonzero(mapped))


if __name__ == '__main__':
    main()

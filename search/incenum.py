"""Incremental (column-by-column) enumeration of admissible patterns for windows too large for
2^|W| enumeration.  W is reordered column-major (x outermost), each constraint is applied as soon
as its scope is inside the enumerated columns.  Returns patterns as int64 bitmasks over the
ORIGINAL order of W."""
import numpy as np
from certlib import OFFSETS, add

def con_scope(kind, b, vis):
    sc = [b] + [add(b, (o[0], o[1], 0)) for o in vis]
    if kind == 'life':
        sc.append(add(b, (0, 0, 1)))
    elif kind == 'lifew':
        sc.append(add(b, (0, 0, -1)))
    return sc

def _filter(pats, cons_now, pos):
    for (kind, b, vis) in cons_now:
        bit = lambda q: (pats >> pos[q]) & 1
        cnt = np.zeros(len(pats), dtype=np.int8)
        for o in vis:
            cnt += bit(add(b, (o[0], o[1], 0))).astype(np.int8)
        cur = bit(b).astype(np.int8)
        hid = 8 - len(vis)
        if kind in ('life', 'lifew'):
            nxt = bit(add(b, (0, 0, 1) if kind == 'life' else (0, 0, -1))).astype(bool)
            good = np.zeros(len(pats), dtype=bool)
            for e in range(hid + 1):
                c = cnt + e
                alive = (c == 3) | ((cur == 1) & (c == 2))
                good |= (alive == nxt)
        else:
            good = (cur == 0) | (cnt <= kind[1])
        pats = pats[good]
    return pats

def enumerate_admissible(W, cons, verbose=False, chunk=1 << 25):
    xs = sorted(set(q[0] for q in W))
    order = sorted(range(len(W)), key=lambda k: (W[k][0], W[k][2], W[k][1]))
    pos = {W[k]: r for r, k in enumerate(order)}      # new bit position
    pats = np.zeros(1, dtype=np.int64)
    done = set()
    nb = 0
    for x in xs:
        col = [q for q in W if q[0] == x]
        m = len(col)
        sub = np.arange(1 << m, dtype=np.int64)
        have = set(q for q in W if q[0] <= x)
        cons_now = []
        for ci, (kind, b, vis) in enumerate(cons):
            if ci in done:
                continue
            if all(q in have for q in con_scope(kind, b, vis)):
                done.add(ci); cons_now.append((kind, b, vis))
        # new bits are positions nb .. nb+m-1 (col cells are contiguous in the new order)
        rows = max(1, chunk >> m)
        parts = []
        for s0 in range(0, len(pats), rows):
            ext = (pats[s0:s0 + rows, None] | (sub[None, :] << nb)).ravel()
            parts.append(_filter(ext, cons_now, pos))
        pats = np.concatenate(parts)
        nb += m
        if verbose:
            print(f"  column x={x}: {len(pats)} partial patterns", flush=True)
    assert len(done) == len(cons)
    # map back to original bit order
    out = np.zeros(len(pats), dtype=np.int64)
    for q, r in pos.items():
        out |= ((pats >> r) & 1) << W.index(q)
    return np.sort(out)

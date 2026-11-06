"""V3 (ROADMAP, impossibility plan): lifetime of the 3x4 fake face's walls in its own support.

The cheapest fake 3x4 solution (p2_glue_vertex.py 3 4 0.07: density 58/113, glue frequency 20/113)
has a support S of 210 pair patterns, 3 wide x 4 tall (logs/p2_vertex_34.npy, 40 flagged glue;
closed under the mirror, the flip and the phase exchange).  S contains no window of dead, stripes
or double stripes, so its walls do not live in a stripe background; the test is in the support
subshift itself.  A free strip of height h (no boundary rows) along x: a band is K columns x h
rows in which every window of the support's shape lies in S; consecutive bands overlap in K - 1
columns.  Two orientations:
  O1: windows 3 wide x 4 tall, K = 3 (the 4-cell side across the strip);
  O2: windows 4 wide x 3 tall (S transposed), K = 4 (the 4-cell side along the strip).
For h = 4 .. HMAX: are glue windows on bi-infinite walks (a row-strip of an S-only configuration),
on cycles (periodic), and the longest run of consecutive glue-carrying bands (wall lifetime L; a
cyclic run is infinite).  Any S-only configuration restricted to h rows is a bi-infinite walk, so
"no glue on bi-infinite walks" at some h means S-only configurations contain no glue at all.
usage (from search/gadget): python3 fake_wall.py [HMAX]"""
import os
import sys
import time
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
sys.path.insert(0, os.path.abspath('..'))


def support():
    cwd = os.getcwd()
    os.chdir('..')
    from p2avg_lp import setup
    W, _, _ = setup(3, 4)
    v = np.load('logs/p2_vertex_34.npy')
    os.chdir(cwd)
    idx = {q: b for b, q in enumerate(W)}
    return idx, [int(c) for c in v[:, 0]], set(int(c) for c in v[v[:, 2] == 1, 0])


def window_rows(code, idx, orient):
    """The window as a tuple of row codes (K cells x 2 phases, bits d + K t), top to bottom."""
    if orient == 1:                                   # 3 wide x 4 tall: cell (d - 1, j - 2)
        K, H = 3, 4
        cell = lambda d, j, t: idx[(d - 1, j - 2, t)]
    else:                                             # transposed: 4 wide x 3 tall, cell (a, b) <- (b - 1, a - 2)
        K, H = 4, 3
        cell = lambda d, j, t: idx[(j - 1, d - 2, t)]
    return tuple(sum(((code >> cell(d, j, t)) & 1) << (d + K * t) for t in (0, 1) for d in range(K))
                 for j in range(H))


def bands(S_rows, K, H, h):
    """All h-row bands (tuples of row codes) whose H-row windows are in S_rows (DFS)."""
    pref = {}
    for wnd in S_rows:
        pref.setdefault(wnd[:H - 1], []).append(wnd[H - 1])
    starts = {wnd[:H - 1] for wnd in S_rows}
    out = []
    stack = [list(p) for p in starts]
    while stack:
        b = stack.pop()
        if len(b) == h:
            out.append(tuple(b))
            continue
        for r in pref.get(tuple(b[-(H - 1):]), []):
            stack.append(b + [r])
    return out


def analyse(B, glue_rows, K, H):
    """Graph on (K-1)-column states; glue = glue windows in the band."""
    if not B:
        return None
    A = np.array(B, dtype=np.int64)                   # (n, h) row codes, bits d + K t
    n, h = A.shape
    def cols(lo, hi):                                 # key of columns lo..hi-1 over all rows
        out = np.zeros(n, dtype=np.int64)
        sh = 0
        for j in range(h):
            for t in (0, 1):
                for d in range(lo, hi):
                    out |= ((A[:, j] >> (d + K * t)) & 1) << sh
                    sh += 1
        return out
    src, dst = cols(0, K - 1), cols(1, K)
    g = np.zeros(n, dtype=np.int64)
    gl = set(glue_rows)
    for j in range(h - H + 1):
        g += np.array([tuple(row[j:j + H]) in gl for row in B], dtype=np.int64)
    # trim to bi-infinite walks
    keep = np.ones(n, dtype=bool)
    while True:
        s, d = src[keep], dst[keep]
        ok = np.isin(s, d) & np.isin(d, s)
        if ok.all():
            break
        keep[np.flatnonzero(keep)[~ok]] = False
    s, d, gg = src[keep], dst[keep], g[keep]
    res = dict(bands=n, kept=int(keep.sum()), glue_bands=int((g > 0).sum()), glue_biinf=int((gg > 0).sum()))
    if len(s) == 0:
        res.update(glue_cyc=0, L=0)
        return res
    nodes, inv = np.unique(np.r_[s, d], return_inverse=True)
    a, b = inv[:len(s)], inv[len(s):]
    m = len(nodes)
    M = csr_matrix((np.ones(len(a), np.int8), (a, b)), shape=(m, m))
    _, lab = connected_components(M, directed=True, connection='strong')
    res['glue_cyc'] = int(((gg > 0) & (lab[a] == lab[b])).sum())
    ga, gb = a[gg > 0], b[gg > 0]
    if len(ga) == 0:
        res['L'] = 0
        return res
    Mg = csr_matrix((np.ones(len(ga), np.int8), (ga, gb)), shape=(m, m))
    _, lg = connected_components(Mg, directed=True, connection='strong')
    if (lg[ga] == lg[gb]).any():
        res['L'] = 'infinite'
        return res
    indeg = np.bincount(gb, minlength=m)
    out = [[] for _ in range(m)]
    for u, v in zip(ga.tolist(), gb.tolist()):
        out[u].append(v)
    dist = np.zeros(m, dtype=np.int64)
    stack = [u for u in range(m) if indeg[u] == 0]
    while stack:
        u = stack.pop()
        for v in out[u]:
            dist[v] = max(dist[v], dist[u] + 1)
            indeg[v] -= 1
            if indeg[v] == 0:
                stack.append(v)
    res['L'] = int(dist.max())
    return res


def main():
    hmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    idx, S, glue = support()
    print(f"fake 3x4 face: {len(S)} support patterns, {len(glue)} glue", flush=True)
    for orient, K, H in ((1, 3, 4), (2, 4, 3)):
        S_rows = [window_rows(c, idx, orient) for c in S]
        G_rows = [window_rows(c, idx, orient) for c in glue]
        name = 'O1 (3 wide x 4 tall)' if orient == 1 else 'O2 (4 wide x 3 tall)'
        print(f"=== {name}", flush=True)
        for h in range(H, hmax + 1):
            t0 = time.time()
            B = bands(S_rows, K, H, h)
            r = analyse(B, G_rows, K, H)
            if r is None:
                print(f"  h = {h}: no bands", flush=True)
                break
            print(f"  h = {h}: {r['bands']} bands, {r['kept']} on bi-infinite walks; glue bands "
                  f"{r['glue_bands']}, on bi-infinite walks {r['glue_biinf']}, on cycles {r['glue_cyc']}; "
                  f"longest glue run {r['L']} ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main()

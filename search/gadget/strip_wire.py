"""Wires (ROADMAP U3): transfer graphs of a strip between two fixed backgrounds.

A horizontal strip of w rows (y = 0 .. w-1) runs along x; below it (y < 0) a periodic background
Gb, above it (y >= w) a periodic background Gt, each with its own alignment.  A configuration of
period dividing 2 that equals the backgrounds outside the strip is a bi-infinite walk in the graph
whose nodes are (x mod q, column x-1, column x) (a column = w cells x 2 phases, bit 2y + t) and
whose edges are the valid 3-column bands: the 3x3 pair window centred at (x, y) is admissible for
y = -1 .. w (rows -2 and w+1 come from the backgrounds, whose own equations hold).  Exact: a walk
is valid iff every band on it is.

Information can travel along the strip only between strongly connected components (SCCs): the
state at one end of a long strip lies in some SCC C, the state at the other end in an SCC reachable
from C.  Two SCCs with no path in either direction make a 2-state wire (the label is preserved); a
path in one direction only makes a diode; a single recurrent SCC transmits nothing over long
distances.  Weight of an edge: live cell-phases of the middle column minus w (excess over density
1/2); for density-1/2 backgrounds the heaviest cycle mean must be <= 0 (else stacking the line
defect gives a counterexample), and the zero-deficit wires are the SCCs of the tight subgraph.
usage (from search/gadget): python3 strip_wire.py W BOTTOM[:ox,oy] TOP[:ox,oy] [W2 ...]
  backgrounds: names in p2sat.BACKGROUNDS (dead, vstripes, hstripes)"""
import os
import sys
import time
from math import gcd
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
sys.path.insert(0, '..')
import p2sat as ps


def good_table():
    cwd = os.getcwd()
    os.chdir('..')
    from p2_family_core import tables
    from p2_thin_colgen import row_codes
    _, _, adm = tables()
    os.chdir(cwd)
    return adm[row_codes()]          # [row y-1, row y, row y+1] -> admissible (centre row y)


def parse_bg(s):
    name, _, al = s.partition(':')
    ox, oy = (int(v) for v in al.split(',')) if al else (0, 0)
    return name, ps.BACKGROUNDS[name], ox, oy


def bg_row(G, ox, oy, y, x):
    """Row code (bits d + 3t) of background cells (x-1+d, y), d = 0, 1, 2."""
    _, qy, qx = G.shape
    return sum(int(G[t, (y + oy) % qy, (x - 1 + d + ox) % qx]) << (d + 3 * t) for t in (0, 1) for d in range(3))


def bands(good, w, rows_lo, rows_hi):
    """All valid sequences of free row codes r_0 .. r_{w-1} between fixed rows (r_-2, r_-1) and
    (r_w, r_w+1), as an int array (n, w)."""
    a, b = rows_lo
    c, d = rows_hi
    # S[k]: pairs (r_{k-2}, r_{k-1}) that can be completed to the top (k = w: rows w-2, w-1 known)
    S = [None] * (w + 1)
    fin = good[:, :, c] & good[:, c, d][None, :]   # pairs (r_{w-2}, r_{w-1}) closing to the top
    S[w] = fin
    for k in range(w - 1, 0, -1):                 # S[k][u, v]: exists r_k with good[u, v, r_k] and S[k+1][v, r_k]
        S[k] = (good & S[k + 1][None, :, :]).any(axis=2)
    # forward from (a, b): r_0 must satisfy good[a, b, r_0]
    if w == 0:
        return np.zeros((1, 0), dtype=np.int64) if good[a, b, c] and fin[b, c] else np.zeros((0, 0), dtype=np.int64)
    r0 = np.flatnonzero(good[a, b, :] & (S[1][b, :] if w >= 1 else True))
    W = r0[:, None].astype(np.int64)
    prev = np.full(len(W), b, dtype=np.int64)
    for k in range(1, w):
        u, v = (W[:, -2] if k >= 2 else prev), W[:, -1]
        cand = good[u, v, :] & S[k + 1][v, :] if k + 1 <= w else good[u, v, :]
        cnt = cand.sum(axis=1)
        nz = np.nonzero(cand)
        W = np.column_stack([np.repeat(W, cnt, axis=0), nz[1]])
    # final checks are implied by S, but verify
    u = W[:, -2] if w >= 2 else np.full(len(W), b)
    assert good[u, W[:, -1], c].all() and good[W[:, -1], c, d].all()
    return W


def columns(W, w):
    """Left, middle and right strip columns (bit 2y + t) of each band."""
    cols = [np.zeros(len(W), dtype=np.int64) for _ in range(3)]
    for y in range(w):
        for t in (0, 1):
            for d in range(3):
                cols[d] |= ((W[:, y] >> (d + 3 * t)) & 1) << (2 * y + t)
    return cols


def build(good, w, bot, top):
    _, Gb, oxb, oyb = bot
    _, Gt, oxt, oyt = top
    q = Gb.shape[2] * Gt.shape[2] // gcd(Gb.shape[2], Gt.shape[2])
    src, dst, wt = [], [], []
    live = np.array([bin(m).count('1') for m in range(1 << (2 * w))], dtype=np.int64)
    for x in range(q):
        lo = (bg_row(Gb, oxb, oyb, -2, x), bg_row(Gb, oxb, oyb, -1, x))
        hi = (bg_row(Gt, oxt, oyt - w, w, x), bg_row(Gt, oxt, oyt - w, w + 1, x))
        B = bands(good, w, lo, hi)
        if len(B) == 0:
            continue
        L, M, R = columns(B, w)
        sh = 1 << (2 * w)
        src.append(((x - 1) % q) * sh * sh + L + M * sh)
        dst.append(x * sh * sh + M + R * sh)
        wt.append(live[M] - w)
    return np.concatenate(src), np.concatenate(dst), np.concatenate(wt), q


def trim(src, dst):
    """Keep the edges between nodes with a predecessor and a successor (repeat to a fixed point)."""
    keep = np.ones(len(src), dtype=bool)
    while True:
        s, d = src[keep], dst[keep]
        ok = np.isin(s, d) & np.isin(d, s)
        if ok.all():
            return keep
        keep[np.flatnonzero(keep)[~ok]] = False


def heaviest_mean_ok(n, s, d, wt):
    """Bellman-Ford potential with weights wt; returns (True, h) if no positive cycle (wt + h[s] <= h[d])."""
    h = np.zeros(n, dtype=np.int64)
    o = np.argsort(d, kind='stable')
    s, d, wt = s[o], d[o], wt[o]
    st = np.flatnonzero(np.r_[True, d[1:] != d[:-1]])
    tg = d[st]
    for it in range(4 * n + 10):
        best = np.maximum.reduceat(h[s] + wt, st)
        g = best > h[tg]
        if not g.any():
            return True, h
        h[tg[g]] = best[g]
        if h.max() > 10 * n:
            return False, h
    return False, h


def scc_report(n, s, d, label, show=12):
    """SCCs with a cycle and the reachability among them."""
    M = csr_matrix((np.ones(len(s), dtype=np.int8), (s, d)), shape=(n, n))
    nc, lab = connected_components(M, directed=True, connection='strong')
    inside = lab[s] == lab[d]
    cyc = np.unique(lab[s[inside]])
    size = np.bincount(lab, minlength=nc)
    # condensation reachability among cyclic SCCs (transitive closure over the DAG of all SCCs)
    cs, cd = lab[s[~inside]], lab[d[~inside]]
    k = {c: i for i, c in enumerate(cyc)}
    K = len(cyc)
    reach = None
    if K <= 4000:
        # topological order of the condensation (Kahn), then propagate reachable cyclic SCCs backwards
        indeg = np.bincount(np.unique(np.c_[cs, cd], axis=0)[:, 1], minlength=nc) if len(cs) else np.zeros(nc, int)
        E = np.unique(np.c_[cs, cd], axis=0) if len(cs) else np.zeros((0, 2), int)
        out = [[] for _ in range(nc)]
        for a, b in E:
            out[a].append(b)
        order, stack = [], [c for c in range(nc) if indeg[c] == 0]
        indeg = indeg.copy()
        while stack:
            c = stack.pop()
            order.append(c)
            for b in out[c]:
                indeg[b] -= 1
                if indeg[b] == 0:
                    stack.append(b)
        R = np.zeros((nc, K), dtype=bool)
        for c in reversed(order):
            if c in k:
                R[c, k[c]] = True
            for b in out[c]:
                R[c] |= R[b]
        reach = R[cyc]
    return cyc, size[cyc], lab, reach


def wire_pairs(reach):
    """Pairs of cyclic SCCs with no path either way: total, with a common ancestor SCC (a fork:
    something upstream can emit either), with a common descendant (a join), and with both (a
    diamond: a 2-state wire between two gadgets)."""
    if reach is None:
        return None
    R = reach.astype(np.float32)
    inc = ~reach & ~reach.T
    np.fill_diagonal(inc, False)
    anc = (R.T @ R) > 0          # common ancestor (reach is reflexive)
    des = (R @ R.T) > 0
    f = lambda m: int((inc & m).sum()) // 2
    return dict(incomparable=f(np.ones_like(inc)), fork=f(anc), join=f(des), diamond=f(anc & des),
                oneway=int((reach & ~reach.T).sum()))


def slab_excess(G, oyt, oyb):
    """Excess over density 1/2 (live cell-phases per column, averaged over x) of the background slab
    between two stacked copies of the strip: rows of G from oyt (first row above a strip) to
    oyb - 1 (last row below the next one), cyclically; whole periods of G add nothing."""
    _, qy, qx = G.shape
    e = G.sum(axis=(0, 2)) / qx - 1           # per row: live cell-phases per column minus 1
    m = (oyb - 1 - oyt) % qy + 1
    v = sum(e[(oyt + j) % qy] for j in range(m))
    assert abs(v - round(v)) < 1e-9
    return int(round(v))


def analyse(w, bot, top, good, show=12):
    t0 = time.time()
    src, dst, wt, q = build(good, w, bot, top)
    keep = trim(src, dst)
    src, dst, wt = src[keep], dst[keep], wt[keep]
    nodes, inv = np.unique(np.r_[src, dst], return_inverse=True)
    n = len(nodes)
    s, d = inv[:len(src)], inv[len(src):]
    print(f"w = {w}, bottom {bot[0]}:{bot[2]},{bot[3]}, top {top[0]}:{top[2]},{top[3]} (x-period {q}): "
          f"{n} states and {len(s)} edges on bi-infinite walks ({time.time() - t0:.1f}s)", flush=True)
    if n == 0:
        return
    cyc, sz, lab, reach = scc_report(n, s, d, 'all')
    # background state: strip equal to the bottom background continued (if valid) is one node
    dens_half = all(ps.BACKGROUNDS[b[0]].sum() * 2 == ps.BACKGROUNDS[b[0]].size for b in (bot, top))
    if dens_half and bot[0] == top[0]:
        corr = slab_excess(bot[1], top[3], bot[3])
        wt = wt + corr
    elif dens_half:
        dens_half = False                  # stacking needs the same background on both sides
    pairs = wire_pairs(reach)
    print(f"  {len(cyc)} SCCs with cycles, sizes (largest) {sorted(sz.tolist(), reverse=True)[:show]}; "
          f"pairs: {pairs}", flush=True)
    if dens_half:
        ok, h = heaviest_mean_ok(n, s, d, wt)
        if not ok:
            print("  POSITIVE CYCLE: a line defect with excess over 1/2 (check!)", flush=True)
            return
        r = wt + h[s] - h[d]
        t = r == 0
        cyc2, sz2, lab2, reach2 = scc_report(n, s[t], d[t], 'tight')
        inside = lab2[s[t]] == lab2[d[t]]
        pairs2 = wire_pairs(reach2)
        # zero-deficit SCCs = tight SCCs; their reachability in the full graph decides whether
        # they can switch at a cost
        print(f"  heaviest cycle mean <= 0 (no positive line defect); zero-deficit (tight) SCCs: "
              f"{len(cyc2)}, sizes {sorted(sz2.tolist(), reverse=True)[:show]}; pairs in the tight "
              f"subgraph: {pairs2}", flush=True)
        if len(cyc2) > 1:
            full = lab[[np.flatnonzero(lab2 == c)[0] for c in cyc2]]
            fc = np.unique(full)
            print(f"  the tight SCCs lie in {len(fc)} SCCs of the full graph", flush=True)
    return dict(n=n, e=len(s), scc=len(cyc), pairs=pairs)


def main():
    good = good_table()
    args = sys.argv[1:]
    bot, top = parse_bg(args[1]), parse_bg(args[2])
    ws = [int(args[0])] + [int(a) for a in args[3:]]
    for w in ws:
        analyse(w, bot, top, good)


if __name__ == '__main__':
    main()


def cycle_in(n, s, d, members):
    """A shortest cycle through the first member, inside the SCC given by the member set."""
    mem = set(members.tolist())
    adj = {}
    for a, b in zip(s.tolist(), d.tolist()):
        if a in mem and b in mem:
            adj.setdefault(a, []).append(b)
    start = int(members[0])
    prev, frontier = {start: None}, [start]
    while frontier:
        nxt = []
        for u in frontier:
            for v in adj.get(u, []):
                if v == start:
                    path = [u]
                    while prev[path[-1]] is not None:
                        path.append(prev[path[-1]])
                    return path[::-1]
                if v not in prev:
                    prev[v] = u
                    nxt.append(v)
        frontier = nxt
    return [start]


def draw(nodes, path, w):
    """Phase-0 and phase-1 pictures of the strip along a cycle (columns = the middle columns)."""
    sh = 1 << (2 * w)
    cols = [(int(nodes[u]) % (sh * sh)) // sh for u in path]
    out = []
    for t in (0, 1):
        out.append("\n".join("    " + "".join('#' if (c >> (2 * y + t)) & 1 else '.' for c in cols * 3)
                             for y in range(w)))
    return out


def show(w, bot, top, good, which='all', maxshow=8):
    src, dst, wt, q = build(good, w, bot, top)
    keep = trim(src, dst)
    src, dst, wt = src[keep], dst[keep], wt[keep]
    nodes, inv = np.unique(np.r_[src, dst], return_inverse=True)
    n = len(nodes)
    s, d = inv[:len(src)], inv[len(src):]
    if which == 'tight':
        ok, h = heaviest_mean_ok(n, s, d, wt)
        t = (wt + h[s] - h[d]) == 0
        s, d = s[t], d[t]
    cyc, sz, lab, reach = scc_report(n, s, d, which)
    for i, c in enumerate(cyc[np.argsort(sz)][:maxshow]):
        mem = np.flatnonzero(lab == c)
        path = cycle_in(n, s, d, mem)
        a, b = draw(nodes, path, w)
        print(f"  SCC {c}: {len(mem)} states, a cycle of length {len(path)} (three periods shown):")
        print("   phase 0:\n" + a + "\n   phase 1:\n" + b)


def diamonds(w, bot, top, good, which='all', maxshow=2):
    """Show the diamond pairs: two SCCs C0, C1 with no path either way, a common ancestor P and a
    common descendant S (cycles drawn for P, C0, C1, S)."""
    src, dst, wt, q = build(good, w, bot, top)
    keep = trim(src, dst)
    src, dst, wt = src[keep], dst[keep], wt[keep]
    nodes, inv = np.unique(np.r_[src, dst], return_inverse=True)
    n = len(nodes)
    s, d = inv[:len(src)], inv[len(src):]
    if which == 'tight':
        ok, h = heaviest_mean_ok(n, s, d, wt)
        t = (wt + h[s] - h[d]) == 0
        s, d = s[t], d[t]
    cyc, sz, lab, reach = scc_report(n, s, d, which)
    inc = ~reach & ~reach.T
    np.fill_diagonal(inc, False)
    shown = 0
    for i in range(len(cyc)):
        for j in range(i + 1, len(cyc)):
            if not inc[i, j]:
                continue
            P = [p for p in range(len(cyc)) if reach[p, i] and reach[p, j]]
            S = [z for z in range(len(cyc)) if reach[i, z] and reach[j, z]]
            if not P or not S:
                continue
            print(f"diamond: C0 = SCC {cyc[i]} ({sz[i]} states), C1 = SCC {cyc[j]} ({sz[j]} states), "
                  f"common ancestors {[int(cyc[p]) for p in P]}, common descendants {[int(cyc[z]) for z in S]}")
            for name, k in (('P', P[0]), ('C0', i), ('C1', j), ('S', S[0])):
                mem = np.flatnonzero(lab == cyc[k])
                path = cycle_in(n, s, d, mem)
                a, b = draw(nodes, path, w)
                print(f"  {name} (SCC {cyc[k]}, {len(mem)} states, cycle length {len(path)}):\n   phase 0:\n{a}\n   phase 1:\n{b}")
            shown += 1
            if shown >= maxshow:
                return


def structures(w, bot, top, good):
    """Cyclic SCCs: (SCC size, columns of one cycle, x-position mod q of its first column, q),
    largest first."""
    src, dst, wt, q = build(good, w, bot, top)
    keep = trim(src, dst)
    src, dst = src[keep], dst[keep]
    nodes, inv = np.unique(np.r_[src, dst], return_inverse=True)
    n = len(nodes)
    s, d = inv[:len(src)], inv[len(src):]
    cyc, sz, lab, _ = scc_report(n, s, d, 'all')
    sh = 1 << (2 * w)
    out = []
    for c in cyc[np.argsort(-sz)]:
        mem = np.flatnonzero(lab == c)
        path = cycle_in(n, s, d, mem)
        cols = [(int(nodes[u]) % (sh * sh)) % sh for u in path]       # first column of each node
        pos = int(nodes[path[0]]) // (sh * sh)
        out.append((len(mem), cols, pos, q))
    return out


def can_switch(w, bot, top, A, B, m, L):
    """Is there a configuration on a box of L (or L + 1) columns and the strip rows widened by m on
    each side (background beyond) whose two leftmost columns follow structure A and whose two
    rightmost columns follow B?  A, B: (columns, pos, q).  A is pinned at one phase (translation
    invariance); the phase of B is a disjunction over its cycle."""
    _, Gb, oxb, oyb = bot
    _, Gt, oxt, oyt = top
    colsA, posA, q = A
    colsB, posB, _ = B
    pb = len(colsB)

    def bgval(t, X, y):
        if y < 0:
            return int(Gb[t, (y + oyb) % Gb.shape[1], (X + oxb) % Gb.shape[2]])
        return int(Gt[t, (y - w + oyt) % Gt.shape[1], (X + oxt) % Gt.shape[2]])
    X0 = posA
    ylo, yhi = -m, w - 1 + m
    for LL in sorted({L, L + q - 1}):
        bs = [b for b in range(pb) if (posB + b - (X0 + LL - 2)) % q == 0]
        if not bs:
            continue
        mdl = ps.Model()
        for x in range(LL):
            X = X0 + x
            for y in range(ylo - 2, yhi + 3):
                if y < ylo or y > yhi or (x >= LL - 2 and not 0 <= y < w):
                    for t in (0, 1):
                        mdl.fix(t, x, y, bgval(t, X, y))
                elif x < 2:
                    for t in (0, 1):
                        v = (colsA[x % len(colsA)] >> (2 * y + t)) & 1 if 0 <= y < w else bgval(t, X, y)
                        mdl.fix(t, x, y, v)
                else:
                    mdl.free([(x, y)])
        mdl.constrain({(x, y) for x in range(1, LL - 1) for y in range(ylo - 1, yhi + 2)})
        z = []
        for b in bs:
            mdl.nv += 1
            zb = mdl.nv
            z.append(zb)
            for k, x in enumerate((LL - 2, LL - 1)):
                col = colsB[(b + k) % pb]
                for y in range(w):
                    for t in (0, 1):
                        v = mdl.var[(t, x, y)]
                        mdl.add([-zb, v if (col >> (2 * y + t)) & 1 else -v])
        mdl.add(z)
        ok = mdl.solve()
        mdl.close()
        if ok:
            return True
    return False


def terminate(w, bot, top, good, M=6, Ls=(8, 12, 16, 20)):
    """For every cyclic SCC other than the largest: the least margin m (and box length) at which it
    switches to the largest SCC's structure, in each direction (None: not up to m = M)."""
    S = structures(w, bot, top, good)
    if not S:
        print(f"w = {w}, {bot[0]}:{bot[2]},{bot[3]} | {top[0]}:{top[2]},{top[3]}: no states", flush=True)
        return []
    # base: the SCC of the background continued through the strip, if that is a state; else the largest
    _, Gb, oxb, oyb = bot
    q = S[0][3]
    bgcol = lambda x: sum(int(Gb[t, (y + oyb) % Gb.shape[1], (x + oxb) % Gb.shape[2]]) << (2 * y + t)
                          for y in range(w) for t in (0, 1))
    ib = 0
    for k, (size, cols, pos, _) in enumerate(S):
        if any(cols[i] == bgcol(pos + i) and cols[(i + 1) % len(cols)] == bgcol(pos + i + 1)
               for i in range(len(cols))):
            ib = k
            break
    S = [S[ib]] + S[:ib] + S[ib + 1:]
    base = (S[0][1], S[0][2], S[0][3])
    print(f"w = {w}, {bot[0]}:{bot[2]},{bot[3]} | {top[0]}:{top[2]},{top[3]}: {len(S)} cyclic SCCs; "
          f"base = {'the background' if ib or S[0][0] else ''} SCC ({S[0][0]} states)", flush=True)
    res = []
    for k, (size, cols, pos, q) in enumerate(S[1:], 1):
        A = (cols, pos, q)
        found = {}
        for dirn, (X, Y) in (('out', (A, base)), ('in', (base, A))):
            found[dirn] = None
            for m in range(0, M + 1):
                for L in Ls:
                    if can_switch(w, bot, top, X, Y, m, L):
                        found[dirn] = (m, L)
                        break
                if found[dirn]:
                    break
        print(f"  SCC {k} ({size} states, period {len(cols)}): ends (A -> base) at margin, length "
              f"{found['out']}; starts (base -> A) at {found['in']}", flush=True)
        res.append(found)
    return res

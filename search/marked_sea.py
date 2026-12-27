"""A table for marked strips: a period-2 table where no mark is in sight (the sea), a short memory next to marks (2026-12-27, ROADMAP P.2).

States: D(w, m) = the last n letters w and the marks m read with the last nm of them (letters: search/marked_graph.py, a mark is read with the letter of the next column);
        S(s, v) = the state s of the period-2 table and the last three letters v (the vertex knows two of them already).
D(w, 0) is replaced by S of the period-2 run over w from its start, if the table accepts w.  From S(s, v) a letter without marks steps as in the period-2 table; if that rejects, or the
letter has a mark, everything but the last n letters is forgotten (n = 3) and the run goes on in D.  So a run forgets the sea at every defect and starts again behind it.
Any such table is sound.  It keeps the vertical flip, not the exchange of the generations, which marks do not have.

usage: marked_sea.py SEA.npz|- SECTOR.npy|all GRAPH_PREFIX [NM=2] [N=3]     env LOG2CAP.   SEA '-': no sea, the words alone.  NM = 0: drop_table (the sea is left before a defect)"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG            # noqa: E402


def sea_table(tab, nm=2, n=3, log=print):
    """tab: K x 16 (state 0 the start, -1 rejects)."""
    assert n >= 3 and nm >= 2
    K, nw = len(tab), 16 ** n
    tab = tab.astype(np.int64)
    # the period-2 run over the n letters of w, -1 if rejected; the oldest letter is the highest digit
    w = np.arange(nw)
    run = np.zeros(nw, dtype=np.int64)
    for j in range(n - 1, -1, -1):
        run = np.where(run >= 0, tab[np.maximum(run, 0), (w >> (4 * j)) & 15], -1)
    # numbers: D(w, m) = m * nw + w; S = nd + index of s * nw + w.  S keeps n letters too, so that a defect can hand them to D
    nd = nw * 4 ** nm
    into = lambda w_, m_: np.where((m_ == 0) & (run[w_] >= 0), nd + run[w_] * nw + w_, m_ * nw + w_)   # noqa: E731
    e = np.arange(64)
    g, mk = e & 15, e >> 4
    start = 0                                               # D(0, 0): only dead cells so far; it may be replaced by S at the next step
    codes, rows, seen, front = [], [], np.zeros(0, dtype=np.int64), np.array([start])
    while len(front):
        d = front < nd
        W, M = np.where(d, front % nw, (front - nd) % nw), np.where(d, front // nw, 0)
        w2 = (W[:, None] * 16 + g) % nw
        m2 = (M[:, None] * 4 + mk) % 4 ** nm
        t = into(w2, m2)
        s = np.where(d, 0, (front - nd) // nw)
        st = tab[s][:, g]
        go = ~d[:, None] & (mk == 0) & (st >= 0)
        t = np.where(go, nd + st * nw + w2, t)
        codes.append(front)
        rows.append(t)
        seen = np.union1d(seen, front)
        u = np.unique(t)
        front = u[~np.isin(u, seen)]
    codes, rows = np.concatenate(codes), np.concatenate(rows)
    o = np.argsort(codes)
    new = np.searchsorted(codes[o], rows)
    tab2 = o[new].astype(np.int32)
    d = codes < nd
    W, M = np.where(d, codes % nw, (codes - nd) % nw), np.where(d, codes // nw, 0)
    last = sum(((W >> (4 * j)) & 15 | (((M >> (2 * j)) & 3) << 4 if j < 2 else 0)) << (6 * j) for j in range(3)).astype(np.int32)
    log(f'{len(codes)} states: {int(d.sum())} next to a defect or outside the sea, {int((~d).sum())} in the sea over {K} states of the period-2 table; {int((run < 0).sum())} of {nw} words of {n} letters rejected by it')
    return dict(tab=tab2, last=last, sea=np.where(d, -1, (codes - nd) // nw).astype(np.int32), word=W.astype(np.int32), marks=M.astype(np.int32))


def drop_table(tab, log=print):
    """The sea is left before a defect (three letters, marks of the last two; tab as in sea_table).  Kinds of states:
      0  start words of fewer than three letters, D(w, m) with m != 0, and D(w, 0) for words w that the period-2 table rejects: read anything;
      1  A(w): the next letter has a mark, only such letters are read;
      2  E(w): no mark in sight behind; reads nothing, steps silently to A(w) (letter 51: a mark comes next) or into the sea (60);
      3  S(s, v): in the sea; reads letters without marks only, and steps silently (48) to B(v) when the letter after the next has a mark;
      0  B(v) reads one letter without a mark and becomes A.
    Which way a run goes depends on the word of the row pair alone, so both strips that contain it go the same way. """
    K, nw = len(tab), 16 ** 3
    tab = tab.astype(np.int64)
    w = np.arange(nw)
    run = np.zeros(nw, dtype=np.int64)
    for j in (2, 1, 0):
        run = np.where(run >= 0, tab[np.maximum(run, 0), (w >> (4 * j)) & 15], -1)
    e = np.arange(64)
    g, mk = e & 15, e >> 4
    # code ranges: start words (1 + 16 + 1024), D (16 * nw; m = 0 only for rejected words), A, B, E (nw each), S (K * nw)
    o1, o2, oD = 1, 17, 1041
    oA, oB, oE = oD + 16 * nw, oD + 17 * nw, oD + 18 * nw
    oS = oE + nw
    bad = run < 0

    def land(w_, m_):                                        # after a letter is read outside the sea
        return np.where((m_ == 0) & ~bad[w_], oE + w_, oD + m_ * nw + w_)
    codes, rows, seen, front = [], [], np.zeros(0, dtype=np.int64), np.array([0])
    while len(front):
        f = front[:, None]
        t = np.full((len(front), 64), -1, dtype=np.int64)
        z = f == 0
        t = np.where(z & (mk == 0), o1 + g, t)               # the first letter: the marks of the column before it are not known (seeds: 0)
        z = (f >= o1) & (f < o2)
        t = np.where(z, o2 + ((f - o1) * 16 + g) * 4 + mk, t)
        z = (f >= o2) & (f < oD)
        x = np.where(z, f - o2, 0)
        t = np.where(z, land((x >> 2) * 16 + g, (x & 3) * 4 + mk), t)
        z = (f >= oD) & (f < oA)
        x = np.where(z, f - oD, 0)
        t = np.where(z, land((x % nw * 16 + g) % nw, (x // nw * 4 + mk) % 16), t)
        z = (f >= oA) & (f < oB)
        x = np.where(z, f - oA, 0)
        t = np.where(z & (mk > 0), oD + mk * nw + (x * 16 + g) % nw, t)
        z = (f >= oB) & (f < oE)
        x = np.where(z, f - oB, 0)
        t = np.where(z & (mk == 0), oA + (x * 16 + g) % nw, t)
        z = (f >= oE) & (f < oS)
        x = np.where(z, f - oE, 0)
        t = np.where(z & (e == 51), oA + x, t)
        t = np.where(z & (e == 60), oS + run[x] * nw + x, t)
        z = f >= oS
        x = np.where(z, f - oS, 0)
        st = tab[(x // nw)[:, 0]][:, g]
        w2 = (x % nw * 16 + g) % nw
        t = np.where(z & (mk == 0), np.where(st >= 0, oS + st * nw + w2, land(w2, np.zeros_like(w2))), t)      # a letter that the table rejects: its word starts again
        t = np.where(z & (e == 48), oB + x % nw, t)
        codes.append(front)
        rows.append(t)
        seen = np.union1d(seen, front)
        u = np.unique(t)
        u = u[u >= 0]
        front = u[~np.isin(u, seen)]
    codes, rows = np.concatenate(codes), np.concatenate(rows)
    o = np.argsort(codes)
    tab2 = np.where(rows >= 0, o[np.minimum(np.searchsorted(codes[o], rows), len(o) - 1)], -1).astype(np.int32)
    c = codes
    kind = np.select([c < oA, c < oB, c < oE, c < oS], [0, 1, 0, 2], 3)
    W = np.select([c == 0, c < o2, c < oD, c < oA, c < oB, c < oE, c < oS], [0 * c, c - o1, (c - o2) >> 2, (c - oD) % nw, c - oA, c - oB, c - oE], (c - oS) % nw)
    M = np.select([c < o2, c < oD, c < oA], [0 * c, (c - o2) & 3, (c - oD) // nw], 0)
    last = sum(((W >> (4 * j)) & 15 | (((M >> (2 * j)) & 3) << 4 if j < 2 else 0)) << (6 * j) for j in range(3))
    last = (last | (kind >= 2).astype(np.int64) << 20).astype(np.int32)
    n = np.bincount(kind, minlength=4)
    log(f'{len(codes)} states: {n[3]} in the sea over {K} states of the period-2 table, {n[2]} between, {n[1]} before a mark, {n[0]} others; {int(bad.sum())} of {nw} words of three letters rejected by it')
    return dict(tab=tab2, last=last, sea=np.where(c >= oS, (c - oS) // nw, -1).astype(np.int32), kind=kind.astype(np.int8), word=W.astype(np.int32), marks=M.astype(np.int32))


def main():
    sea, sector, out = sys.argv[1:4]
    nm, n = int(sys.argv[4]) if len(sys.argv) > 4 else 2, int(sys.argv[5]) if len(sys.argv) > 5 else 3
    cap, wl = int(os.environ.get('LOG2CAP', '26')), MG.window_bits(sector)
    T = MG.local(n, nm) if sea == '-' else drop_table(np.load(sea)['tab']) if nm == 0 else sea_table(np.load(sea)['tab'], nm, n)
    MG.build(T, wl, out, cap)
    ne = len(MG.load(out)['c'])
    R = MG.reduce(T, np.fromfile(out + '.used', dtype=np.uint8))
    MG.build(R, wl, out, cap)
    ed = MG.load(out)
    assert len(ed['c']) == ne, 'the reduced table has another graph'
    MG.save(R, out + '.table.npz')
    k, q = ((ed['key'] >> np.uint64(s) & np.uint64(0x1FFFFFF)).astype(np.int64) for s in (25, 0))
    if 'sea' in R:
        inn = (R['sea'][k] >= 0) & (R['sea'][q] >= 0)
        print(f'{len(R["tab"])} states; {int(inn.sum())} of {len(k)} vertices and {int(ed["deg"].astype(np.int64)[inn].sum())} of {ne} rows have both row pairs in the sea', flush=True)


if __name__ == '__main__':
    main()

"""A table for marked strips: a period-2 table where no mark is in sight (the sea), a short memory next to marks (2026-12-27, ROADMAP P.2).

States: D(w, m) = the last n letters w and the marks m read with the last nm of them (letters: search/marked_graph.py, a mark is read with the letter of the next column);
        S(s, v) = the state s of the period-2 table and the last three letters v (the vertex knows two of them already).
D(w, 0) is replaced by S of the period-2 run over w from its start, if the table accepts w.  From S(s, v) a letter without marks steps as in the period-2 table; if that rejects, or the
letter has a mark, everything but the last n letters is forgotten (n = 3) and the run goes on in D.  So a run forgets the sea at every defect and starts again behind it.
Any such table is sound.  It keeps the vertical flip, not the exchange of the generations, which marks do not have.

usage: marked_sea.py SEA.npz|- SECTOR.npy|all GRAPH_PREFIX [NM=2] [N=3]     env LOG2CAP.   SEA '-': no sea, the words alone"""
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


def main():
    sea, sector, out = sys.argv[1:4]
    nm, n = int(sys.argv[4]) if len(sys.argv) > 4 else 2, int(sys.argv[5]) if len(sys.argv) > 5 else 3
    cap, wl = int(os.environ.get('LOG2CAP', '26')), MG.window_bits(sector)
    T = MG.local(n, nm) if sea == '-' else sea_table(np.load(sea)['tab'], nm, n)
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

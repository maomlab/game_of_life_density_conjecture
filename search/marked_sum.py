"""A sum of certificates (2026-12-30, ROADMAP I.4).  Tables T_1 ... T_J that all refine one coarser table C.  Certificate j proves  mean of (chi + g_j) <= eta  with g_1 + ... + g_J = 0, so their average proves
mean of chi <= eta.  g_j may be any function that every table can read: here any function of the ROWS of the graph of C (state pair, letters, marks).  The sizes add, where one table that knows what all of them
know has products.  Dual: every table has its own law of strips, consistent up to its own memory, and all agree on the rows of C.  So the value lies between that of the joint table and the least of the separate ones.
(search/strip_additive.py, period 2, 2026-12-24, linked only the frequencies of the window classes: 2 % of the gain of the joint table.)

usage: marked_sum.py COARSE_GRAPH COARSE_POINT.npz SECTOR.npy|all OUT.npz TABLE1.npz TABLE2.npz ...     the tables from marked_split.py (`old`: the state of C under every state)
env LOG2CAP, TIME_WIDTH (-5), TOL, MAXIT, OMEGA_MIN, LINK=0 (no link: every part has its own coefficients only through eta, the largest of the values: a control)"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG            # noqa: E402
import marked_lp as ML               # noqa: E402
import strip_fast_lp as FL           # noqa: E402

E = os.environ


def coarse_rows(ed, od, old):
    """the row of the coarser graph under every row"""
    im, up, fl = ML.old_vertices(od['key'], ed['key'], old)
    assert (im >= 0).all(), 'a vertex over none of the coarser graph'
    src = np.repeat(np.arange(len(ed['key'])), ed['deg'].astype(np.int64))
    c, bits = ed['c'].astype(np.int64), ed['blk'][src].astype(np.int64)
    silent = (bits >> 30 & c >> 6 | bits >> 31 & c >> 7) & 1 > 0
    c = np.where(up[src], np.where(silent, c & 63, fl[c & 63]) | ((c >> 6) & 1) << 7 | (c >> 7) << 6, c)
    os_ = np.repeat(np.arange(len(od['key'])), od['deg'].astype(np.int64)) * 256 + od['c'].astype(np.int64)
    o = np.argsort(os_, kind='stable')
    want = im[src] * 256 + c
    at = np.minimum(np.searchsorted(os_[o], want), len(o) - 1)
    ok = os_[o][at] == want
    if not ok.all():                                         # a vertex of C that is its own flip lists a row or its image
        w2 = im[src] * 256 + (np.where(silent, c & 63, fl[c & 63]) | ((c >> 6) & 1) << 7 | (c >> 7) << 6)
        a2 = np.minimum(np.searchsorted(os_[o], w2), len(o) - 1)
        at, ok = np.where(ok, at, a2), ok | (os_[o][a2] == w2)
    assert ok.all(), f'{int((~ok).sum())} rows over none of the coarser graph'
    return o[at]


def union(parts):
    """one table and one graph from several, side by side: states and vertices are numbered on"""
    K = np.cumsum([0] + [len(T['tab']) for T, _ in parts])
    n = np.cumsum([0] + [len(ed['key']) for _, ed in parts])
    sh = lambda k: (np.uint64(k) << np.uint64(25)) + np.uint64(k)   # noqa: E731
    T = dict(tab=np.concatenate([np.where(T['tab'] >= 0, T['tab'] + k, -1) for (T, _), k in zip(parts, K)]).astype(np.int32), last=np.concatenate([T['last'] for T, _ in parts]),
             old=np.concatenate([T['old'] for T, _ in parts]), flip=np.concatenate([np.where((m := MG.flip_map(T['tab'])) >= 0, m, np.arange(len(m))) + k for (T, _), k in zip(parts, K)]))
    ed = dict(key=np.concatenate([e['key'] + sh(k) for (_, e), k in zip(parts, K)]), deg=np.concatenate([e['deg'] for _, e in parts]), c=np.concatenate([e['c'] for _, e in parts]),
              dst=np.concatenate([e['dst'] + np.int32(k) for (_, e), k in zip(parts, n)]), blk=np.concatenate([e['blk'] for _, e in parts]))
    return T, ed, n


def main():
    g0, p0, sector, out, *tables = sys.argv[1:]
    od, wl, parts, link = MG.load(g0), MG.window_bits(sector), [], []
    for j, f in enumerate(tables):
        T, g = dict(np.load(f)), f'{out}.g{j}'
        MG.build(T, wl, g + 'u', int(E.get('LOG2CAP', '26')))
        MG.prune(g + 'u', g)
        ed = MG.load(g)
        parts.append((T, ed))
        link.append(coarse_rows(ed, od, T['old'].astype(np.int64)) + 1)
        for e in ('c', 'dst', 'key', 'deg', 'blk', 'tab', 'last', 'wl', 'meta', 'used'):
            for q in (g, g + 'u'):
                if os.path.lexists(f'{q}.{e}'):
                    os.remove(f'{q}.{e}')
    T, ed, n = union(parts)
    lk = None
    if E.get('LINK', '1') == '1' and len(parts) > 1:
        lk = dict(row=np.concatenate(link).astype(np.int32), part=np.repeat(np.arange(len(parts)), np.diff(n)), nc=len(od['c']), parts=len(parts))
    else:
        lk = dict(row=np.zeros(len(ed['c']), dtype=np.int32), part=np.zeros(len(ed['key'])), nc=1, parts=2)
    op = ML.MarkedOp(ed, T, tw=int(E.get('TIME_WIDTH', '-5')), link=lk)
    y0, mu0, om = ML.lift(op, T, p0, g0)
    v = op.viol(y0)
    ML.say(f'start: eta {y0[0]:.7f}, worst violation {v[1]:.1e}')
    res = FL.solve(op, tol=float(E.get('TOL', '1e-5')), max_iter=int(E.get('MAXIT', '8000')), omega0=om, omega_min=float(E.get('OMEGA_MIN', '1e-6')), log=lambda m: print(m, flush=True), log_every=30.0, y0=y0, mu0=mu0)
    v = op.viol(res.y)
    ML.say(f'SUM of {len(tables)}: {[len(e["c"]) for _, e in parts]} = {len(ed["c"])} rows over {len(od["c"])}, link {E.get("LINK", "1")}: eta = {res.primal_obj:.7f} (dual {res.dual_obj:.7f}, kkt {res.kkt:.1e}, {res.iterations} iterations); worst violation {v[1]:.1e}')
    np.savez(out, y=res.y, mu=res.mu, eta=res.primal_obj, dual=res.dual_obj, kkt=res.kkt)


if __name__ == '__main__':
    main()

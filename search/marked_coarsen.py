"""Merge states of a marked table whose memory does not pay (search/strip_coarsen.py for 64 letters; 2026-12-28, ROADMAP P.6): the step back after a split, to free rows.

Two states with the same steps, the same last letters and the same kind differ only in something that the table forgets with the next letter; the two halves of a state that was split
start like that.  Merging them is sound whatever is merged, but their potentials have to agree afterwards.  What that costs is estimated from the solved point:
I(family) = sum over its states j and letters g of mass(j, g) |phi(j, g) - mean phi(., g)|.  A family is merged if I < PRICE * value * (share of the rows that it frees): splitting earns
about 0.76 % of the value for 1 % more rows (loop of 2026-12-28), so PRICE = 0.4 gives up at most half of what the rows are worth.  The flip carries families to families with the same I.

The solved point goes along: the multipliers of merged rows are added up (exact: every constraint of the merged programme on the multipliers is a sum of old ones), h is the smallest over
the merged vertices (every row stays satisfied as far as the members' phi agree), u and Theta do not know the table.

usage: marked_coarsen.py GRAPH POINT.npz SECTOR.npy|all NEW_GRAPH NEW_POINT.npz      env PRICE (0.4), MOST (no potential moves further than this; none), PASSES (3), LOG2CAP      (GRAPH.table.npz is the table)
SHARE=0.15: instead of PRICE, one pass over the families whose potentials differ least for the rows they free, until about this share of the rows is gone (for tables of value 0, search/marked_shrink.py)"""
import os
import subprocess
import sys
import tempfile
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG             # noqa: E402
import marked_lp as ML                # noqa: E402

TINY = 1e-15                                      # where the multipliers have no mass the plain mean decides
T0 = time.time()


def say(m):
    print(f'{m} ({time.time() - T0:.0f}s)', flush=True)


def masses(graph, mu, K, sv):
    """mass(state, letter) of the multipliers (places, values), the same for a state and its flip"""
    with tempfile.TemporaryDirectory(dir=os.environ.get('EDGES_DIR')) as td:
        MG.write_lists(td + '/mu', *mu)
        subprocess.run([MG.binary('marked_defect'), graph, td + '/mu', td + '/m'], check=True)
        m = np.zeros(K * 64)
        m[np.fromfile(td + '/m.ctx', dtype=np.int64)] = np.fromfile(td + '/m.m').reshape(-1, 64).sum(axis=1)
    m = m.reshape(K, 64)
    m = m + m[sv][:, MG.FLIP64]
    return m / m.sum()


def families(T):
    """number of the class of states with equal steps, equal last letters and equal kind"""
    s = np.concatenate([T['tab'], T['last'][:, None]] + ([T['kind'][:, None]] if 'kind' in T else []), axis=1).astype(np.int32)
    f = np.unique(np.ascontiguousarray(s).view(np.dtype((np.void, 4 * s.shape[1]))).ravel(), return_inverse=True)[1].ravel()
    f = f.astype(np.int64) + 1
    f[0] = 0                                                 # the start stays alone
    return np.unique(f, return_inverse=True)[1].ravel()


def means(f, m, phi):
    """phi of the merged classes, what the merge costs, and how far the members are from the mean at most"""
    F = int(f.max()) + 1
    out, I, far = np.zeros((F, 64)), np.zeros(F), np.zeros(F)
    for g in range(64):
        w = m[:, g] + TINY
        out[:, g] = np.bincount(f, w * phi[:, g], F) / np.bincount(f, w, F)
        d = np.abs(phi[:, g] - out[f, g])
        I += np.bincount(f, m[:, g] * d, F)
        np.maximum.at(far, f, d)
    return out, I, far


def merge(T, m, phi, rows, value, price, rounds, most=np.inf):
    """-> table, phi, new state of every state"""
    at, spent, freed = np.arange(len(T['tab'])), 0.0, 0.0
    total = rows.sum() / 2                                   # every row reads a pair above and one below
    for r in range(rounds):
        K, sv, f = len(T['tab']), MG.flip_map(T['tab'].astype(np.int64)), families(T)
        n, (_, I, far) = np.bincount(f), means(f, m, phi)
        top = np.zeros(len(n))
        np.maximum.at(top, f, rows)
        free = np.bincount(f, rows, len(n)) - top
        take = (n > 1) & (I < price * value * free / total) & (far <= most)
        img = np.zeros(len(n), dtype=bool)                   # a family and its flip together
        img[f[sv]] = take[f]
        take &= img
        say(f'pass {r}: {K} states, {int((n > 1).sum())} families with {int(n[n > 1].sum())} states; merging {int(take.sum())} of them, {int((n[take] - 1).sum())} states less, '
            f'for {I[take].sum():.2e} of the value; about {100 * free[take].sum() / total:.1f} % of the rows')
        if r == 0:                                           # what other prices would give up and free in this pass
            some = [(q, (n > 1) & (I < q * value * free / total) & (far <= most)) for q in (0.5 * price, price, 1.5 * price, 2 * price, 4 * price)]
            say('  by price: ' + ', '.join(f'{q:.3g}: {100 * free[t].sum() / total:.1f} % of the rows for {100 * I[t].sum() / max(value, TINY):.2f} % of the value' for q, t in some))
        if not take.any():
            break
        spent, freed = spent + I[take].sum(), freed + free[take].sum() / total
        _, rep, q = np.unique(np.where(take[f], K + f, np.arange(K)), return_index=True, return_inverse=True)
        q = q.ravel()
        o = np.argsort(np.where(np.arange(len(rep)) == q[0], -1, rep), kind='stable')      # the start first
        num = np.empty(len(rep), dtype=np.int64)
        num[o] = np.arange(len(rep))
        new, order = num[q], rep[o]
        phi = means(new, m, phi)[0]
        m = np.stack([np.bincount(new, m[:, g], len(rep)) for g in range(64)], axis=1)
        big = np.zeros(len(rep))
        np.maximum.at(big, new, rows)
        R = T['tab'][order].astype(np.int64)
        T = {k: v[order] for k, v in T.items() if k not in ('tab', 'old')}
        T['tab'] = np.where(R >= 0, new[np.maximum(R, 0)], -1).astype(np.int32)
        rows, at = big, new[at]
    sv = MG.flip_map(T['tab'].astype(np.int64))              # raises if the symmetry is lost
    assert (sv >= 0).all() and np.abs(phi + phi[sv][:, MG.FLIP64]).max() < 1e-9
    MG.check(T)
    say(f'{len(at)} -> {len(T["tab"])} states, for {spent:.2e} of the value {value:.6f}; about {100 * freed:.1f} % of the rows')
    return T, phi, at


def price_of(T, m, phi, rows, share, most=np.inf):
    """the price times value at which one pass of merge frees about this share of the rows"""
    sv, f, total = MG.flip_map(T['tab'].astype(np.int64)), families(T), rows.sum() / 2
    n, (_, I, far) = np.bincount(f), means(f, m, phi)
    top = np.zeros(len(n))
    np.maximum.at(top, f, rows)
    free = (np.bincount(f, rows, len(n)) - top) / total
    img = np.zeros(len(n), dtype=np.int64)
    img[f[sv]] = f
    ok = np.flatnonzero((n > 1) & (far <= most) & (far[img] <= most) & (free > 0))
    cost = np.maximum(I[ok], I[img[ok]]) / np.minimum(free[ok], np.maximum(free[img[ok]], 1e-300))
    o = np.argsort(cost, kind='stable')
    k = min(int(np.searchsorted(np.cumsum(free[ok][o]), share)), len(o) - 1)
    return float(cost[o[k]]) * (1 + 1e-9) + 1e-300


def carry(od, Z, ed, phi, at):
    """the point on the merged graph"""
    im, up, fl = ML.old_vertices(ed['key'], od['key'], at)
    assert (im >= 0).all(), 'a vertex has no image'
    h = np.full(len(ed['key']), np.inf)
    np.minimum.at(h, im, Z['h'])
    lost = ~np.isfinite(h)
    h[lost] = Z['h'].min()
    r, m = MG.multipliers(Z)
    src, m = np.searchsorted(np.cumsum(od['deg'], dtype=np.int64), r, side='right'), m.astype(np.float64)
    b, bits, v = MG.pick(od['c'], r).astype(np.int64), od['blk'][src].astype(np.int64), im[src]
    silent = (bits >> 30 & b >> 6 | bits >> 31 & b >> 7) & 1 > 0
    turned = np.where(silent, b & 63, fl[b & 63]) | (b >> 6 & 1) << 7 | (b >> 7) << 6
    first = np.concatenate([[0], np.cumsum(ed['deg'], dtype=np.int64)])
    c = np.fromfile(ed['c'].filename, dtype=np.uint8) if isinstance(ed['c'], np.memmap) else ed['c']
    e = ML.places(ed['deg'], first, c, v, np.where(up[src], turned, b).astype(np.uint8))
    bad = np.flatnonzero(e < 0)                              # at a vertex that is its own flip a row may be listed by its image
    k = ed['key'][v[bad]].astype(np.uint64)
    x, y, p, q = (((k >> np.uint64(s)) & np.uint64(w)).astype(np.int64) for s, w in ((56, 63), (50, 63), (25, 0x1FFFFFF), (0, 0x1FFFFFF)))
    own = (fl[x] == x) & (fl[y] == y) & (p == q)
    bad = bad[own]
    e[bad] = ML.places(ed['deg'], first, c, v[bad], np.where(up[src[bad]], b[bad], turned[bad]).astype(np.uint8))
    gone = e < 0
    ue, i = np.unique(e[~gone], return_inverse=True)
    mu = np.bincount(i.ravel(), m[~gone], len(ue))
    s = np.searchsorted(first, e[~gone], side='right') - 1
    net = np.bincount(s, m[~gone], len(h)) - np.bincount(MG.pick(ed['dst'], ue)[i.ravel()] & 0x7FFFFFFF, m[~gone], len(h))
    n0 = np.bincount(src, m, len(im)) - np.bincount(MG.pick(od['dst'], r) & 0x7FFFFFFF, m, len(im))
    say(f'multipliers: {m.sum():.6f} on {len(r)} rows -> {mu.sum():.6f} on {int((mu > 0).sum())}, {int(gone.sum())} without an image; largest imbalance at a vertex {np.abs(net).max():.1e} '
        f'(before {np.abs(n0).max():.1e}), in all {np.abs(net).sum():.1e} ({np.abs(n0).sum():.1e}); {int(lost.sum())} vertices are new')
    return dict(h=h, key=ed['key'], phi=phi, mu_at=ue, mu_val=mu.astype(np.float32), **{f: Z[f] for f in Z.files if f not in ('h', 'key', 'phi', 'mu', 'mu_at', 'mu_val')})


def sparse(od, Z, T, phi, at, new, wl):
    """the point on the merged graph, of which only the vertices and the rows with a multiplier are made (csrc/marked_quotient.c, 2026-12-30): the split needs no others, and the solve after it neither.
    NEW.rows: how many there would be, about: for every vertex as many as the vertex above it with the most rows has.  NEW.map.*: the merged state and vertex of every one of the graph before, whose rows say
    what splitting a merged state costs (csrc/marked_defect.c, count MAP)"""
    import ctypes
    L, n64, p = MG.shared('marked_quotient'), ctypes.c_int64, lambda a: ctypes.c_void_p(a.ctypes.data)
    L.images.restype = n64
    to, key = np.ascontiguousarray(at, dtype=np.int64), np.empty(len(od['key']), dtype=np.uint64)
    n = L.images(n64(len(key)), p(od['key']), n64(len(to)), p(to), p(key))
    assert n > 0
    key = key[:n].copy()
    im, up, fl = ML.old_vertices(key, od['key'], at)
    assert (im >= 0).all(), 'a vertex has no image'
    h, deg, blk, h0 = np.full(n, np.inf), np.zeros(n, dtype=np.uint16), np.empty(n, dtype=np.uint32), np.ascontiguousarray(Z['h'], dtype=np.float64)
    L.collect(n64(len(im)), p(im), p(up), p(h0), p(od['deg']), p(od['blk']), p(h), p(deg), p(blk))
    r, m = MG.multipliers(Z)
    src = np.searchsorted(np.cumsum(od['deg'], dtype=np.int64), r, side='right')
    b, bits = MG.pick(od['c'], r).astype(np.int64), od['blk'][src].astype(np.int64)
    silent = (bits >> 30 & b >> 6 | bits >> 31 & b >> 7) & 1 > 0
    turned = np.where(silent, b & 63, fl[b & 63]) | (b >> 6 & 1) << 7 | (b >> 7) << 6
    row, i = np.unique(im[src] << 8 | np.where(up[src], turned, b), return_inverse=True)
    mu, some = np.bincount(i.ravel(), m.astype(np.float64), len(row)), np.bincount(row >> 8, minlength=n).astype(np.uint16)
    rows = int(deg.sum(dtype=np.int64))
    np.array([n, len(row)], dtype=np.int64).tofile(new + '.meta')
    np.array([rows], dtype=np.int64).tofile(new + '.rows')
    for e, a in dict(key=key, deg=some, blk=blk, c=(row & 255).astype(np.uint8), wl=wl.astype(np.uint8), last=T['last'].astype(np.int32)).items():
        a.tofile(f'{new}.{e}')
    with open(new + '.tab', 'wb') as f:
        np.array([len(T['tab'])], dtype=np.int32).tofile(f)
        T['tab'].astype(np.int32).tofile(f)
    to.astype(np.int32).tofile(new + '.map.state'), im.astype(np.uint32).tofile(new + '.map.at'), up.astype(np.uint8).tofile(new + '.map.up')
    if os.path.lexists(new + '.map.key'):
        os.remove(new + '.map.key')
    os.symlink(os.path.basename(new) + '.key', new + '.map.key')
    say(f'rows {len(od["c"])} -> about {rows} ({100 * rows / len(od["c"]) - 100:+.1f} %), vertices {len(im)} -> {n}; made: the {len(row)} rows with a multiplier')
    d, d0 = MG.view(new)['dst'][:], MG.pick(od['dst'], r) & 0x7FFFFFFF
    net, n0 = np.bincount(row >> 8, mu, n) - np.bincount(d, mu, n), np.bincount(src, m, len(im)) - np.bincount(d0, m, len(im))
    say(f'multipliers: {m.sum():.6f} on {len(r)} rows -> {mu.sum():.6f} on {len(row)}; largest imbalance at a vertex {np.abs(net).max():.1e} (before {np.abs(n0).max():.1e}), in all {np.abs(net).sum():.1e} ({np.abs(n0).sum():.1e})')
    return dict(h=h, key=key, phi=phi, mu_at=np.arange(len(row)), mu_val=mu.astype(np.float32), **{f: Z[f] for f in Z.files if f not in ('h', 'key', 'phi', 'mu', 'mu_at', 'mu_val')})


def main():
    graph, point, sector, new, out = sys.argv[1:6]
    T, Z = ML.load_table(graph), np.load(point)
    assert 'wide' not in Z.files or int(Z['wide_n']) < 0, 'the tie on wider blocks needs the letters that a merge forgets'      # < 0: marked_lp.FourTies, for which three are enough
    K, od = len(T['tab']), MG.view(graph)
    assert np.array_equal(od['key'], Z['key'])
    k, q = ((od['key'].astype(np.uint64) >> np.uint64(s) & np.uint64(0x1FFFFFF)).astype(np.int64) for s in (25, 0))
    sv, deg = MG.flip_map(T['tab'].astype(np.int64)), od['deg'].astype(np.float64)
    rows = np.bincount(k, deg, K) + np.bincount(q, deg, K)
    m = masses(graph, MG.multipliers(Z), K, sv)
    phi, rows, most = Z['phi'].astype(np.float64), (rows + rows[sv]) / 2, float(os.environ.get('MOST', 'inf'))
    if 'SHARE' in os.environ:
        w = (T['tab'] >= 0) * rows[:, None]                    # at value 0 the multipliers sit on few states: half of the weight goes to the rows, or all other families would cost nothing
        m = (m + w / w.sum()) / 2
        value, price, passes = price_of(T, m, phi, rows, float(os.environ['SHARE']), most), 1.0, 1
    else:
        value, price, passes = max(float(Z['eta']), float(Z['dual']), 0.0), float(os.environ.get('PRICE', '0.4')), int(os.environ.get('PASSES', '3'))
    T, phi, at = merge(T, m, phi, rows, value, price, passes, most)
    del k, q, deg, m
    MG.save(T, new + '.table.npz')
    if os.environ.get('SPARSE_MERGE', '0') == '1':
        np.savez(out + '.tmp.npz', **sparse(od, Z, T, phi, at, new, MG.window_bits(sector)))
        os.replace(out + '.tmp.npz', out)
        return
    MG.build_pruned(T, MG.window_bits(sector), new, int(os.environ.get('LOG2CAP', '28')))
    ed = MG.view(new)
    say(f'rows {len(od["c"])} -> {len(ed["c"])} ({100 * len(ed["c"]) / len(od["c"]) - 100:+.1f} %), vertices {len(od["key"])} -> {len(ed["key"])}')
    np.savez(out + '.tmp.npz', **carry(od, Z, ed, phi, at))
    os.replace(out + '.tmp.npz', out)


if __name__ == '__main__':
    main()

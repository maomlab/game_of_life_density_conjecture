"""An exact certificate for a marked programme whose rows do not fit on the card (2026-12-27, ROADMAP P.5), from a point of search/marked_work.py.

  part    the nearly tight rows between vertices with a row in and a row out, written as a graph of their own, with the point on it: OUT.part.*, OUT.part.npz
          (then: WHOLE=1 marked_exact.py OUT.part OUT.part.npz OUT.sub    the exact stage on that graph)
  whole   the integers of OUT.sub.exact.npz on the part, the rounded point elsewhere, f rounded so that it sums to 0 over the eight images of every block: every row of the whole graph
          in integers by csrc/marked_bf.c, which finds h itself: OUT.exact.npz.  Before that a pass in floating point says how far off the rows outside the part are.
  value   the point of search/marked_lp.py (the whole LP on one card) as a state for `positive`: its value, the least eta for which some h makes every row hold, by value iteration on all rows (card).
  positive   when the value need not be 0 (2026-12-28): phi, f and Theta of a state of search/marked_stages.py rounded to integers over D, eta the state's value and a little more, h in
          integers on every row by csrc/marked_bf.c: OUT.exact.npz.  No card, no small programme.
Only `whole` or `positive`, and the independent search/marked_check.py after it, count as proof.

usage: marked_work_exact.py part|whole|positive GRAPH STATE.npz OUT;  marked_work_exact.py value GRAPH POINT.npz STATE.npz        env THETA=0.005 CARD MAXROWS SWEEPS THREADS; positive: D=2^26 MORE=3e-6 (added to the value) MAXSW"""
import os
import subprocess
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG            # noqa: E402
import marked_lp as ML               # noqa: E402
import marked_work as MW             # noqa: E402

E, say = os.environ, MW.say


def part(graph, state, out):
    T, F, pt = ML.load_table(graph), MW.Full(graph), MW.Point.load(state)
    pt.eta = 0.0
    cuts = known = None
    if os.path.realpath(state) == os.path.realpath(out + '.next.npz'):       # `whole` found rows outside the last part violated: they join, and the last part stays
        e = np.load(out + '.part.npz')['rows']
        cuts = e, np.searchsorted(F.first, e, side='right') - 1, F.targets(e).astype(np.int64)
        if os.path.exists(out + '.sub.tight.npy'):           # the rows that had to be tight on the last part have to be on this one too: search/marked_exact.py goes on from them (2027-01-01)
            known = e[np.load(out + '.sub.tight.npy')]
    top, theta, e, s, d = MW.choose(F, pt, float(E.get('THETA', '0.005')), float(E.get('CARD', '12e9')), int(float(E.get('MAXROWS', '4.5e8'))), 0.05, int(E.get('SWEEPS', '60')), cuts=cuts)
    ids = np.unique(s)
    num = np.zeros(F.nv, dtype=np.int32)
    num[ids] = np.arange(len(ids))
    ed = dict(key=F.key[ids], deg=np.bincount(num[s], minlength=len(ids)).astype(np.uint16), c=F.c.numpy()[e], dst=num[d].astype(np.int32), blk=F.blk[ids])
    g = out + '.part'
    np.array([len(ids), len(e)], dtype=np.int64).tofile(g + '.meta')
    for f, dt in (('key', np.uint64), ('deg', np.uint16), ('c', np.uint8), ('dst', np.uint32), ('blk', np.uint32)):
        ed[f].astype(dt).tofile(f'{g}.{f}')
    for f in ('tab', 'last', 'table.npz'):
        if not os.path.exists(f'{g}.{f}'):
            os.symlink(os.path.realpath(f'{graph}.{f}'), f'{g}.{f}')
    op = ML.MarkedOp(ed, T, tw=MW.FOUR, whole=True, double=True)
    reps, prep, _, pzero = op.full
    at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
    np.savez(g + '.npz', eta=0.0, h=pt.h[ids], key=ed['key'], phi=pt.phi.reshape(-1, 64), u=pt.u[op.cosets], cosets=op.cosets, theta=pt.theta[op.pairs], pairs=op.pairs, read=(reps[at] == prep) & ~pzero, rows=e,
             **(dict(wide=pt.wide, wide_id=op.tid, wide_n=MW.FOUR) if MW.FOUR else {}))
    if os.path.exists(out + '.sub.known.npy'):
        os.remove(out + '.sub.known.npy')
    if known is not None:
        o = np.argsort(e)
        at = o[np.minimum(np.searchsorted(e[o], known), len(e) - 1)]
        np.save(out + '.sub.known.npy', np.sort(at[e[at] == known]))
        say(f'{len(known)} rows were tight on the last part, {int((e[at] == known).sum())} of them are in this one')
    pt.save(out + '.point.npz')
    say(f'part: {len(ids)} vertices, {len(e)} rows with slack < {theta:.4f}; the largest violation at eta = 0 on all rows was {top:.2e}')


def integers(blk, pt, tab, D, Z=None, read=None, step=16):
    """phi, the window term and Theta as integers over D; Z, read: those of an exact certificate of a part, which stay as they are"""
    assert Z is None or (int(Z['eta_num']) == 0 and D == int(Z['D']))
    j = np.arange(len(pt.phi))
    m = MG.flip_map(tab)
    m = np.where(m >= 0, m, np.arange(len(m)))
    v = m[j >> 6] * 64 + MG.FLIP64[j & 63]
    PHI = np.rint(pt.phi * D / step).astype(np.int64) * step
    PHI = np.where(v < j, -PHI[v], np.where(v == j, 0, PHI))
    if Z is not None:
        PHI = np.where(read, Z['PHI'].ravel(), PHI)
    assert (PHI[v] == -PHI).all(), 'phi is not odd under the flip'
    th = np.rint(pt.theta * D).astype(np.int64)
    if Z is not None:
        th[Z['pairs']] = Z['theta']
    pre = np.unique(blk & 0x3FFFFFFF).astype(np.int64)
    code = np.unique(ML.images((pre[:, None] << 3 | np.arange(8)).ravel()))
    im = ML.images(code)
    a = np.rint(pt.u * D / 8).astype(np.int64)
    a[im[1]] = a[code]                                       # the same on a block and its flip
    fv = 8 * a[code] - a[im].sum(axis=0)
    if Z is not None:
        at = np.minimum(np.searchsorted(Z['codes'], code), len(Z['codes']) - 1)
        fv = np.where(Z['codes'][at] == code, Z['F'][at], fv)
    full = np.zeros(MW.NB, dtype=np.int64)
    full[code] = fv
    assert (full[im].sum(axis=0) == 0).all() and (full[im[1]] == fv).all(), 'f does not sum to 0 over the images of a block, or not the same upside down'
    x, y, k = ML.planes(code)
    G = np.zeros(MW.NB, dtype=np.int64)
    G[code] = D * (((x >> 7) & 1) + ((y >> 7) & 1) - 1) + fv + th[ML.pair_class(x, y)] - th[ML.pair_class(y, x ^ k)]
    return D, PHI, code, fv, th, G


def four_integers(pt, D):
    """the ties on four columns over D: the values by the numbers of marked_lp.FourTies for csrc/marked_bf.c, and what search/marked_check.py reads: by cells, bit r + 3 i for row r of the column i"""
    return ML.FourTies.integers(MW.FOUR, np.rint(pt.wide * D))


def whole(graph, out):
    T, F, pt = ML.load_table(graph), MW.Full(graph), MW.Point.load(out + '.point.npz')
    Z, P = np.load(out + '.sub.exact.npz'), np.load(out + '.part.npz')
    D, PHI, code, fv, th, G = integers(F.blk, pt, T['tab'], int(Z['D']), Z, P['read'])
    say(f'{len(code)} blocks, D = {D}; phi moved by at most {np.abs(PHI / D - pt.phi).max():.2e} from the point')
    t = F.torch
    at = np.searchsorted(F.key, P['key'])
    start = h = pt.h
    h[at] = -np.fromfile(out + '.sub.h', dtype=np.int64) / D
    pt.core[:] = False
    ties, A, G4 = {}, None, None
    if os.path.exists(out + '.four'):
        os.remove(out + '.four')
    if MW.FOUR:                                              # all their numbers come from the exact stage: it knows every column, read by the part or not
        A, ties = ML.FourTies.integers(MW.FOUR, Z['wide'])
        A.tofile(out + '.four')
        G4 = np.concatenate([G, np.zeros(8, dtype=np.int64), A])
    a = [t.as_tensor(x, device=F.dev) for x in (h, PHI / D, (G4 if MW.FOUR else G) / D)]
    def after():
        pt.h, pt.phi, pt.u, pt.theta = start, PHI / D, np.zeros(MW.NB), th / D
        pt.core[at] = True                                   # `part` settles h outside the last part only: there every row holds with the exact solution's h.  The sweeps here have lifted h
                                                             # behind every cycle that gains: 7.6e6 rows violated on the next part instead of the few that close such a cycle (2027-01-01)
        pt.u[code] = fv / D
        if MW.FOUR:
            pt.wide = Z['wide'] / D
        pt.save(out + '.next.npz')
        return f'{out}.next.npz is the point to take the next part from'
    if E.get('ONLY_NEXT'):                                   # known to be violated
        raise SystemExit(after())
    n, big, left = F.settle(pt, *a, float(E.get('DROP', '0.02')), int(E.get('SWEEPS', '60')))
    top, cnt, *_ = F.near(*a, 1e-9, 0)
    say(f'in floating point: {n} sweeps, last rise {big:.1e}, {left} vertices still rising; largest violation {top:.2e}; rows with slack below ' + ', '.join(f'{c:g}: {x}' for c, x in zip(F.CUTS, cnt)))
    h = a[0].cpu().numpy()
    del a
    F.detach()
    np.rint(-h * D).astype(np.int64).tofile(out + '.h0'), PHI.tofile(out + '.phi'), G.tofile(out + '.gw')
    (F.blk & 0x3FFFFFFF).astype(np.uint32).tofile(out + '.pre')
    pairs, codes = np.arange(1 << 18), code
    use = np.unique(np.concatenate([ML.pair_class(*ML.planes(code)[:2]), ML.pair_class(ML.planes(code)[1], ML.planes(code)[0] ^ ML.planes(code)[2])]))
    N = F.N

    if (top > 1e-3 or (big > 1e-5 and left > 1000)) and not E.get('FORCE'):         # potentials that still rise after all these sweeps: a cycle gains, and the integers would only find it again (7 minutes for 4.9e9 rows)
        raise SystemExit(f'rows outside the part are violated{"" if top > 1e-3 else ": potentials still rise by " + format(big, ".1e") + " a sweep"}; ' + after())
    A = G4 = None
    del F, G
    # h has settled in floating point up to at most 1e-3 a row, so potentials that rise by 0.01 now are on or behind a cycle that gains; with a whole unit as the limit a gain of 1.3e-4 a sweep would have
    # taken 7 500 sweeps to be seen (78 282 windows, 4.9e9 rows, 2026-12-31)
    r = subprocess.run([MG.binary('marked_bf'), graph, out, E.get('MAXSW', '3000'), str(int(D * float(E.get('RISE', '0.01'))))], stdout=subprocess.PIPE, text=True)
    say(f'eta = 0 / {D}: {r.stdout.strip()}')
    if r.returncode:
        raise SystemExit('NO CERTIFICATE: a cycle of positive weight, or not settled; ' + after())
    np.savez(out + '.exact.tmp.npz', eta_num=0, D=D, PHI=PHI.reshape(-1, 64), codes=codes, F=fv, theta=th[use], pairs=pairs[use], **ties)
    os.replace(out + '.exact.tmp.npz', out + '.exact.npz')
    say(f'EXACT eta = 0 / {D}: every one of {N} rows checked in integers')


def value(graph, point, state):
    F, Z = MW.Full(graph), np.load(point)
    assert np.array_equal(Z['key'], F.key) and ('wide' in Z.files) == (MW.FOUR < 0), 'TIME_WIDTH is not that of the point'
    pt = MW.Point(F.nv, F.K)
    pt.eta, pt.h, pt.phi, pt.core = float(Z['eta']), Z['h'].astype(np.float64), Z['phi'].ravel().astype(np.float64), np.ones(F.nv, dtype=bool)
    cos, im = Z['cosets'], ML.images(Z['cosets'])
    pt.u[cos] = pt.u[im[1]] = Z['u']                         # the same on a block and its flip
    pt.theta[Z['pairs']] = Z['theta']
    if MW.FOUR:
        assert int(Z['wide_n']) == MW.FOUR
        pt.wide = Z['wide'].astype(np.float64)
    eta, left = MW.relax(F, None, pt)
    pt.save(state, key=F.key)
    say(f'the LP has eta {float(Z["eta"]):.7f} (dual {float(Z["dual"]):.7f}); on all rows the value is {eta:.7f}: density <= {0.5 + eta / 2:.7f} on these windows, in floating point')
    return eta


def positive(graph, state, out):
    T, Z, pt = ML.load_table(graph), np.load(state), MW.Point.load(state)
    key, blk = np.fromfile(graph + '.key', dtype=np.uint64), np.fromfile(graph + '.blk', dtype=np.uint32)
    D, N = int(E.get('D', 1 << 26)), int(np.fromfile(graph + '.meta', dtype=np.int64)[1])
    eta = int(np.ceil(D * (pt.eta * (1 + 1e-4) + float(E.get('MORE', '3e-6')))))
    at = np.minimum(np.searchsorted(Z['key'], key), len(Z['key']) - 1)
    known = Z['key'][at] == key
    say(f'{len(key)} vertices, {int((~known).sum())} of them unknown to the state; its value {pt.eta:.7f}, here eta = {eta} / {D} = {eta / D:.7f}')
    np.rint(-np.where(known, pt.h[at], pt.h.min()) * D).astype(np.int64).tofile(out + '.h0')
    del at, known, key
    D, PHI, code, fv, th, G = integers(blk, pt, T['tab'], D, step=1)
    x, y, k = ML.planes(code)
    G[code] -= eta
    PHI.tofile(out + '.phi'), G.tofile(out + '.gw')
    ties = {}
    if os.path.exists(out + '.four'):
        os.remove(out + '.four')
    if MW.FOUR:
        A, ties = four_integers(pt, D)
        A.tofile(out + '.four')
        say(f'ties on four columns: {len(ties["psi"])} and {len(ties["mir"])} numbers that are not 0')
        del A
    (blk & 0x3FFFFFFF).astype(np.uint32).tofile(out + '.pre')
    use = np.unique(np.concatenate([ML.pair_class(x, y), ML.pair_class(y, x ^ k)]))
    del G, blk, pt, Z
    r = subprocess.run([MG.binary('marked_bf'), graph, out, E.get('MAXSW', '3000'), '0'], stdout=subprocess.PIPE, text=True)
    say(f'eta = {eta} / {D}: {r.stdout.strip()}')
    if r.returncode:
        raise SystemExit('NO CERTIFICATE: not settled')
    np.savez(out + '.exact.tmp.npz', eta_num=eta, D=D, PHI=PHI.reshape(-1, 64), codes=code, F=fv, theta=th[use], pairs=use, **ties)
    os.replace(out + '.exact.tmp.npz', out + '.exact.npz')
    say(f'EXACT eta = {eta} / {D}: density <= {MG.bound(int(eta), int(D))} on these windows; every one of {N} rows checked in integers')


if __name__ == '__main__':
    E['COMPACT'] = E['SHORT'] = '0'                           # whatever the unit's solves use: the small programme here is in the double layout, and `choose` has to count its bytes
    {'value': lambda: value(*sys.argv[2:5]), 'positive': lambda: positive(*sys.argv[2:5]), 'part': lambda: part(*sys.argv[2:5]), 'whole': lambda: whole(sys.argv[2], sys.argv[4])}[sys.argv[1]]()

"""An exact certificate for a marked programme whose rows do not fit on the card (2026-12-27, ROADMAP P.5), from a point of search/marked_work.py.

  part    the nearly tight rows between vertices with a row in and a row out, written as a graph of their own, with the point on it: OUT.part.*, OUT.part.npz
          (then: WHOLE=1 marked_exact.py OUT.part OUT.part.npz OUT.sub    the exact stage on that graph)
  whole   the integers of OUT.sub.exact.npz on the part, the rounded point elsewhere, f rounded so that it sums to 0 over the eight images of every block: every row of the whole graph
          in integers by csrc/marked_bf.c, which finds h itself: OUT.exact.npz.  Before that a pass in floating point says how far off the rows outside the part are.
Only `whole`, and the independent search/marked_check.py after it, count as proof.

usage: marked_work_exact.py part|whole GRAPH STATE.npz OUT        env THETA=0.005 CARD MAXROWS SWEEPS THREADS"""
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
    top, theta, e, s, d = MW.choose(F, pt, float(E.get('THETA', '0.005')), float(E.get('CARD', '12e9')), int(float(E.get('MAXROWS', '4.5e8'))), 0.05, int(E.get('SWEEPS', '60')))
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
    op = ML.MarkedOp(ed, T, whole=True)
    reps, prep, _, pzero = op.full
    at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
    np.savez(g + '.npz', eta=0.0, h=pt.h[ids], key=ed['key'], phi=pt.phi.reshape(-1, 64), u=pt.u[op.cosets], cosets=op.cosets, theta=pt.theta[op.pairs], pairs=op.pairs, read=(reps[at] == prep) & ~pzero)
    pt.save(out + '.point.npz')
    say(f'part: {len(ids)} vertices, {len(e)} rows with slack < {theta:.4f}; the largest violation at eta = 0 on all rows was {top:.2e}')


def integers(F, pt, Z, read, tab):
    """phi, the window term and Theta as integers over D"""
    D = int(Z['D'])
    assert int(Z['eta_num']) == 0
    j = np.arange(len(pt.phi))
    m = MG.flip_map(tab)
    m = np.where(m >= 0, m, np.arange(len(m)))
    v = m[j >> 6] * 64 + MG.FLIP64[j & 63]
    PHI = np.rint(pt.phi * D / 16).astype(np.int64) * 16
    PHI = np.where(v < j, -PHI[v], np.where(v == j, 0, PHI))
    PHI = np.where(read, Z['PHI'].ravel(), PHI)
    assert (PHI[v] == -PHI).all(), 'phi is not odd under the flip'
    th = np.rint(pt.theta * D).astype(np.int64)
    th[Z['pairs']] = Z['theta']
    pre = np.unique(F.blk & 0x3FFFFFFF).astype(np.int64)
    code = np.unique(ML.images((pre[:, None] << 3 | np.arange(8)).ravel()))
    im = ML.images(code)
    a = np.rint(pt.u * D / 8).astype(np.int64)
    a[im[1]] = a[code]                                       # the same on a block and its flip
    fv = 8 * a[code] - a[im].sum(axis=0)
    at = np.minimum(np.searchsorted(Z['codes'], code), len(Z['codes']) - 1)
    fv = np.where(Z['codes'][at] == code, Z['F'][at], fv)
    full = np.zeros(MW.NB, dtype=np.int64)
    full[code] = fv
    assert (full[im].sum(axis=0) == 0).all() and (full[im[1]] == fv).all(), 'f does not sum to 0 over the images of a block, or not the same upside down'
    x, y, k = ML.planes(code)
    G = np.zeros(MW.NB, dtype=np.int64)
    G[code] = D * (((x >> 7) & 1) + ((y >> 7) & 1) - 1) + fv + th[ML.pair_class(x, y)] - th[ML.pair_class(y, x ^ k)]
    return D, PHI, code, fv, th, G


def whole(graph, out):
    T, F, pt = ML.load_table(graph), MW.Full(graph), MW.Point.load(out + '.point.npz')
    Z, P = np.load(out + '.sub.exact.npz'), np.load(out + '.part.npz')
    D, PHI, code, fv, th, G = integers(F, pt, Z, P['read'], T['tab'])
    say(f'{len(code)} blocks, D = {D}; phi moved by at most {np.abs(PHI / D - pt.phi).max():.2e} from the point')
    t = F.torch
    core = np.zeros(F.nv, dtype=bool)
    at = np.searchsorted(F.key, P['key'])
    h = pt.h
    h[at] = -np.fromfile(out + '.sub.h', dtype=np.int64) / D
    pt.core[:] = core
    a = [t.as_tensor(x, device=F.dev) for x in (h, PHI / D, G / D)]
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
    if top > 1e-3 and not E.get('FORCE'):
        pt.h, pt.phi, pt.u, pt.theta = h, PHI / D, np.zeros(MW.NB), th / D
        pt.u[code] = fv / D
        pt.save(out + '.next.npz')
        raise SystemExit(f'rows outside the part are violated; {out}.next.npz is the point to take the next part from')
    del F, G
    r = subprocess.run([MG.binary('marked_bf'), graph, out, E.get('MAXSW', '3000'), str(D)], stdout=subprocess.PIPE, text=True)
    say(f'eta = 0 / {D}: {r.stdout.strip()}')
    if r.returncode:
        raise SystemExit('NO CERTIFICATE: a cycle of positive weight, or not settled')
    np.savez(out + '.exact.npz', eta_num=0, D=D, PHI=PHI.reshape(-1, 64), codes=codes, F=fv, theta=th[use], pairs=pairs[use])
    say(f'EXACT eta = 0 / {D}: every one of {N} rows checked in integers')


if __name__ == '__main__':
    {'part': lambda: part(*sys.argv[2:5]), 'whole': lambda: whole(sys.argv[2], sys.argv[4])}[sys.argv[1]]()

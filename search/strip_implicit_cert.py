"""An exact bound eta <= p/q from a point of search/strip_implicit_lp.py (SAVE=), on the same symmetry-folded edges
(2026-12-24).

phi and the window term are rounded to multiples of 2^-LOG2Q so that they stay exactly invariant under the vertical flip and
the generation swap (phi odd under the flip) and the window term sums to 0 on every orbit of the dihedral group: then it is a
sum of coboundaries g(Tw) - g(w), which average to 0 over the plane.  For a trial eta csrc/orbit_bf.c looks for a fixed point
of the integer potentials; a fixed point means that no cycle of the product graph has mean excess above eta.  The smallest eta
found by bisection is reported, with density <= 1/2 + eta/2.

usage: BASE_CLASSES= SKEL_CLASSES= FORBID=w EDGES=prefix [LOG2Q=30] [STEP=1e-6] [MAXSW=3000] [OUT=x.npz] [XD_OUT=x.npz (for the checker and the Lean export)]
       python3 search/strip_implicit_cert.py DEPTH point.npz"""
import os
import subprocess
import sys
import tempfile
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strip_implicit_lp as L   # noqa: E402
from gol_density import strips as S  # noqa: E402
import strip_sym as SY  # noqa: E402


def integer_window_term(W, f, D):
    """Integers F with F ~ D f, invariant under swap and vertical flip, sum 0 on every dihedral orbit; checked."""
    W = np.asarray(W, dtype=np.int64)
    let = np.array([S.window_letters(int(w)) for w in W], dtype=np.int64)
    lut = np.full(1 << 18, -1, dtype=np.int64)
    idx = (let[:, 0] << 12) | (let[:, 1] << 6) | let[:, 2]
    lut[idx] = np.arange(len(W))
    perm = lambda t: lut[(t[let[:, 0]] << 12) | (t[let[:, 1]] << 6) | t[let[:, 2]]]   # noqa: E731
    s, v = perm(np.array([SY.swap_col(d) for d in range(64)])), perm(np.array([SY.flip_col(d) for d in range(64)]))
    pos = np.full(int(W.max()) + 1, -1, dtype=np.int64)
    pos[W] = np.arange(len(W))
    gens = [pos[T[W]] for T in S.symmetry_tables(['rot', 'flip'])]

    def orbits(maps):
        c = np.arange(len(W))
        while True:
            n = np.minimum.reduce([c] + [c[g] for g in maps])
            if (n == c).all():
                return c
            c = n
    coset, cls = orbits([s, v]), orbits(gens + [s, v])
    F = 16 * np.rint(f[coset] * D / 16).astype(np.int64)
    reps, cnt = np.unique(coset, return_counts=True)
    order = np.lexsort((cnt, cls[reps]))                   # per class its smallest coset first
    reps, cnt = reps[order], cnt[order]
    first = np.concatenate([[True], cls[reps][1:] != cls[reps][:-1]])
    tot = np.zeros(len(W), dtype=np.int64)
    np.add.at(tot, cls, F)
    small, csz = reps[first], cnt[first]
    assert (tot[cls[small]] % csz == 0).all()
    fix = np.zeros(len(W), dtype=np.int64)
    fix[small] = -tot[cls[small]] // csz
    F += fix[coset]
    chk = np.zeros(len(W), dtype=np.int64)
    np.add.at(chk, orbits(gens), F)                        # the dihedral orbits themselves, without the swap
    assert (chk == 0).all() and (F[s] == F).all() and (F[v] == F).all()
    return idx, F, float(np.abs(F / D - f).max())


def integer_time_term(W, u, D):
    """ALL_PERIODS=1: psi on the 512 blocks of 3 x 3 cells (bit r + 3 i) as integers, one value per class of the dihedral group, and psi(x) - psi(F(x)) on the windows."""
    from time_coupling_tori import CL
    psi = np.rint(u[-(int(CL.max()) + 1):] * D).astype(np.int64)[CL]
    let = np.array([S.window_letters(int(w)) for w in W], dtype=np.int64)
    x, y = ((let[:, 0] >> t & 7) | (let[:, 1] >> t & 7) << 3 | (let[:, 2] >> t & 7) << 6 for t in (0, 3))
    return psi, psi[x] - psi[y]


def write_xd(out, W, PHI, F, D, eta, depth, psi=None, theta=None):
    """The same certificate in the format of search/strip_coupled_exact.py (2026-12-25), read by the independent checker
    (search/strip_bf_implicit.py - CERT) and by the Lean export (which needs FORBID_SPLIT=1).  There phi enters
    as top minus bottom (both upright), and the window term as the coupling functions g_rot, g_flip.  CASCADE_KEEP and CASCADE_PARTS are
    not stored: set them again for the readers."""
    import json
    import strip_cpl
    from gol_density import pairwin
    assert os.environ.get('SKEL_CLASSES') and not os.environ.get('SKEL2_CLASSES') and not int(os.environ.get('EXT', '0'))
    gR, gF = strip_cpl.to_g(W, F)
    keys = np.flatnonzero(PHI)
    ct = pairwin.canon_table()
    np.savez_compressed(out, XD=np.concatenate([PHI[keys], gR, gF]), D=D, keys_phi=keys, W=W, Wg=W, names=np.array(['rot', 'flip']),
                        classes=np.unique(ct[W]), depth=depth, eta_num=eta.numerator, eta_den=eta.denominator, words='', recency='', restart=0,
                        forbid=int(os.environ.get('FORBID') or 0), forbid_split=int(bool(os.environ.get('FORBID_SPLIT'))),
                        skel_classes=np.array([int(r) for r in json.load(open(os.environ['SKEL_CLASSES']))], dtype=np.int64),
                        cascade=1, nested=1, T=np.zeros(0, dtype=np.int64), **({} if psi is None else {'psi': psi}), **({} if theta is None else {'theta': theta}))
    L.say(f'wrote {out}')


def main():
    depth, z = int(sys.argv[1]), np.load(sys.argv[2])
    D = 1 << int(os.environ.get('LOG2Q', '30'))
    W = L.read_classes(os.environ['BASE_CLASSES'])
    assert (z['W'] == W).all()
    tab = L.skeleton(W, depth)
    K = tab.shape[0]
    P, kof = L.pruned(tab)
    with tempfile.TemporaryDirectory(dir=os.environ.get('EDGES_DIR')) as td:
        pre = os.environ.get('EDGES') or os.path.join(td, 'edges')
        ed = L.edges(W, P, pre)
        nv, ne, key = len(ed['key']), len(ed['c']), ed['key'].astype(np.int64)
        ed.clear()
        L.say(f'{nv} vertex orbits, {ne} edge orbits, K {K}')
        *_, prep, sgn, zero = L.phi_space(tab)
        ph = np.rint(z['phi'].ravel().astype(np.float64) * D).astype(np.int64)
        PHI = np.where(zero, 0, sgn * (ph[prep] * sgn[prep]))
        gs, gf = np.array([SY.swap_pair(g) for g in range(16)]), np.array([SY.flip_pair(g) for g in range(16)])
        ss, sv = L.phi_space(tab)[:2]
        P2 = PHI.reshape(K, 16)
        assert (P2[ss][:, gs] == P2).all() and (P2[sv][:, gf] == -P2).all()
        psi = None
        if SY.ALL_PERIODS:                                 # the coupling in time apart from the one over the dihedral group
            psi, G = integer_time_term(W, z['u'], D)
            idx, F0, err = integer_window_term(W, z['f'].astype(np.float64) - G / D, D)
            F = F0 + G
        else:
            idx, F, err = integer_window_term(W, z['f'].astype(np.float64), D)
            F0 = F
        L.say(f'integer potentials over 2^{int(np.log2(D))}; the window term moved by at most {err:.1e}')
        theta = None
        if 'theta' in z.files and len(z['theta']):         # TIME_WIDTH=w: the coupling in time on 3 x w blocks (search/strip_time_words.py)
            import strip_time_words
            w = int(z['theta_n'])
            theta = strip_time_words.blocks(np.rint(z['theta'].astype(np.float64) * D).astype(np.int64), z['theta_id'], w)
            hx, hy = strip_time_words.history(tab, z['key'], w)
            assert (z['key'].astype(np.int64) == key).all()
            ft = os.path.join(td, 'theta')
            np.concatenate([[8 ** w], (hx.astype(np.int64) << 32) | hy, theta, np.zeros(8, dtype=np.int64)]).astype(np.int64).tofile(ft)
            os.environ['TIME_TERM'] = ft
            L.say(f'coupling in time on 3 x {w} blocks: {len(z["theta"])} values')
        chi = np.array([1 if (m >> 1) & 1 and (m >> 4) & 1 else -1 if not (m >> 1) & 1 and not (m >> 4) & 1 else 0 for m in range(64)])
        fp, fw, fh, fo = (os.path.join(td, q) for q in ('phi', 'wx', 'h0', 'hout'))
        PHI.reshape(K, 16)[kof].astype(np.int64).tofile(fp)
        h0, rise = '-', os.environ.get('RISE', '0')        # cold start: potentials rise by several units legitimately, no early stop
        if 'h' in z and len(z['h']) == nv:
            h = z['h'].astype(np.float64)
            if 'upside_down' not in z:                     # a point saved with the bottom state read upright
                M = np.int64(0x1FFFFFF)
                q = z['key'].astype(np.int64)
                old = L.canon_keys(q >> 56, (q >> 50) & 63, (q >> 25) & M, sv[q & M], ss)
                o = np.argsort(old)
                assert (old[o] == key).all()
                h = h[o]
            np.rint(-h * D).astype(np.int64).tofile(fh)
            h0, rise = fh, os.environ.get('RISE', str(D))
        L.say(f'start: {"the saved h" if h0 != "-" else "cold (h = 0)"}; early stop when a potential rises by more than {rise} (0: off)')

        def ok(num):
            WX = np.zeros(1 << 18, dtype=np.int64)
            WX[idx] = D * chi[(idx >> 6) & 63] - num + F
            WX.tofile(fw)
            r = subprocess.run([L.binary('orbit_bf'), pre, fp, fw, h0, os.environ.get('MAXSW', '3000'), fo, rise],
                               stdout=subprocess.PIPE, text=True)
            L.say(f'  eta = {num / D:.9f}: {r.stdout.strip()}')
            assert r.returncode in (0, 1)
            return r.returncode == 0
        step = max(1, int(float(os.environ.get('STEP', '1e-6')) * D))
        lo = int(float(z['eta']) * D)                      # not expected to hold
        d = step
        while not ok(lo + d):
            lo, d = lo + d, 4 * d
            if d > D:
                raise SystemExit('no bound found')
        hi = lo + d
        while hi - lo > step:
            mid = (lo + hi) // 2
            lo, hi = (lo, mid) if ok(mid) else (mid, hi)
        assert ok(hi)
        q = Fraction(hi, D)
        L.say(f'EXACT window-coupling bound{" for all periods" if psi is not None else ""}: eta <= {q.numerator}/{q.denominator} = {float(q):.9f}, density <= {0.5 + float(q) / 2:.9f}; '
              f'every one of {ne} edge orbits checked in integers')
        if os.environ.get('XD_OUT'):
            write_xd(os.environ['XD_OUT'], W, PHI, F0, D, q, depth, psi, theta)
        if os.environ.get('OUT'):
            np.savez_compressed(os.environ['OUT'], eta_num=hi, D=D, PHI=PHI, F=F, W=W, depth=depth, h=np.fromfile(fo, dtype=np.int64))


if __name__ == '__main__':
    main()

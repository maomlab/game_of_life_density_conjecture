"""Independent check of an exact strip certificate on an implicit product ([WS] E.1-E.2, 2026-12-13).

The same check as search/strip_bf_check.py (integer Bellman-Ford from h = 0 over every step edge, no SCC
restriction, no cycle_mean.c, no warm start), but in C over an implicit product (csrc/implicit_bf.c): the
reachable vertices live in a hash table and edges are regenerated from the window bitmap and the skeleton
table on every sweep, so memory is ~32-40 bytes per vertex instead of ~20 bytes per edge plus numpy
temporaries.  OpenMP threads (OMP_NUM_THREADS).

usage (coupled certificates: CLASSES.json may be '-', the skeleton comes from the certificate):
       [WORDS=5555,aaaa] [DEPTH=4] [CASCADE_CLASSES=..json [NO_NEST=1]] [BONUS_CLASSES=HEX,... BONUS_SCALE=b] python3 search/strip_bf_implicit.py CLASSES.json CERT_exact.npz [MAX_SWEEPS]"""
import json
import os
import subprocess
import sys
import tempfile
import time

import numpy as np

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, os.path.join(ROOT, 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


def binary():
    src = os.path.join(ROOT, 'csrc', 'implicit_bf.c')
    exe = os.path.join(ROOT, 'bin', 'implicit_bf')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        os.makedirs(os.path.dirname(exe), exist_ok=True)
        flags = ['-O3', '-march=native']
        cc = os.environ.get('CC', 'cc')
        try:   # OpenMP: gcc -fopenmp; Apple clang needs libomp (-Xpreprocessor -fopenmp -lomp)
            subprocess.run([cc, *flags, '-fopenmp', '-o', exe, src], check=True, capture_output=True)
        except subprocess.CalledProcessError:
            subprocess.run([cc, *flags, '-Wno-unknown-pragmas', '-o', exe, src], check=True)
            print('implicit_bf built without OpenMP (single thread)', flush=True)
    return exe


def flip_table():
    """The reflection i -> -i of every bit of a window code, built here from pairwin.PAIR."""
    idx = {(i, j, tt): pairwin.bit_index(i, j, tt) for (i, j, tt) in pairwin.PAIR}
    out = np.zeros(pairwin.NCODES, dtype=np.int64)
    codes = np.arange(pairwin.NCODES, dtype=np.int64)
    for (i, j, tt), b in idx.items():
        out |= ((codes >> b) & 1) << idx[(-i, j, tt)]
    return out


def coupled_weights(z, W, D, K):
    """(2026-12-14) The weights of a coupled certificate (search/strip_coupled_exact.py), from the definitions:
    phiD (K x 16) from keys_phi and XD, and for every window w (indexed by its letters, as WL)
    WX = D chi(w) - D eta + sum_T [gD_T(T w) - gD_T(w)], chi recomputed from the window's centre cell."""
    from fractions import Fraction
    XD = z['XD'].astype(np.int64)
    keys_phi = z['keys_phi'].astype(np.int64)
    nphi = len(keys_phi)
    phiD = np.zeros((K, 16), dtype=np.int64)
    assert keys_phi.max() < K * 16, 'phi keys outside the skeleton'
    phiD.ravel()[keys_phi] = XD[:nphi]
    eta = Fraction(int(z['eta_num']), int(z['eta_den']))
    assert (eta * D).denominator == 1
    Wc = np.asarray(W, dtype=np.int64)
    assert np.array_equal(Wc, z['W'].astype(np.int64)), 'window set differs'
    Wg = z['Wg'].astype(np.int64) if 'Wg' in z.files else Wc
    b0, b1 = pairwin.bit_index(0, 0, 0), pairwin.bit_index(0, 0, 1)
    chi = ((Wc >> b0) & 1) + ((Wc >> b1) & 1) - 1
    wv = chi.astype(object) * D - int(eta * D)
    names = [str(x) for x in z['names']]
    for ti, name in enumerate(names):
        T = pairwin.rot90_table() if name == 'rot' else flip_table() if name == 'flip' else None
        assert T is not None, name
        gT = XD[nphi + ti * len(Wg): nphi + (ti + 1) * len(Wg)].astype(object)
        on = np.isin(Wc, Wg)
        img = T[Wc[on]]
        assert np.isin(img, Wg).all(), 'g support not closed under ' + name
        wv[on] = wv[on] + gT[np.searchsorted(Wg, img)] - gT[np.searchsorted(Wg, Wc[on])]
    big = max(abs(int(x)) for x in wv)
    assert big < (1 << 62) // 4, 'window weights too large for int64'
    WX = np.zeros(1 << 18, dtype=np.int64)
    for code, v in zip(Wc.tolist(), wv.tolist()):
        l, m, r = S.window_letters(code)
        WX[(l << 12) | (m << 6) | r] = int(v)
    return dict(phiD=phiD, WX=WX, eta=eta, names=names)


def main():
    t0 = time.time()
    z = np.load(sys.argv[2])
    coupled = 'XD' in z.files          # (2026-12-14) a coupled certificate of search/strip_coupled_exact.py
    classes = [int(r) for r in (z['classes'] if coupled and sys.argv[1] == '-' else json.load(open(sys.argv[1])))]
    if coupled:
        assert sorted(classes) == sorted(int(c) for c in z['classes']), 'classes differ from the certificate'
        D = int(z['D'])
    else:
        phiD, D = z['phiD'].astype(np.int64), int(z['D'])
    maxsw = int(sys.argv[3]) if len(sys.argv) > 3 else 100000
    W = np.intersect1d(pairwin.class_members(classes), np.flatnonzero(pairwin.admissible_table()))
    depth = int(z['depth']) if coupled else int(os.environ.get('DEPTH', '4'))
    if coupled and len(z['skel_classes']) if 'skel_classes' in z.files else False:
        assert int(z['cascade']), 'only the cascade among the sector skeletons is rebuilt here'
        os.environ['CASCADE_CLASSES'] = os.path.join(tempfile.mkdtemp(), 'skel.json')
        json.dump([int(r) for r in z['skel_classes']], open(os.environ['CASCADE_CLASSES'], 'w'))
        if not int(z['nested']):
            os.environ['NO_NEST'] = '1'
    if coupled and 'words' in z.files and str(z['words']):
        os.environ['WORDS'] = str(z['words'])
    if os.environ.get('CASCADE_CLASSES'):
        # (2026-12-14) the cascade skeleton of search/strip_cascade_skel.py, rebuilt from its definition
        # (the classes of CASCADE_CLASSES at depths 1..DEPTH, nested total restarts), as in
        # search/strip_group_cert.py; total, so no window is rejected by the skeleton
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from strip_cascade_skel import cascade_skeleton
        Wsk = np.intersect1d(pairwin.class_members([int(r) for r in json.load(open(os.environ['CASCADE_CLASSES']))]),
                             np.flatnonzero(pairwin.admissible_table()))
        sk = S.with_words_env(cascade_skeleton(Wsk, W, depth, nested=not os.environ.get('NO_NEST')))
    else:
        sk = S.with_words_env(S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down')))
    tab = S.skeleton_table(sk)
    if coupled:
        wx = coupled_weights(z, W, D, tab.shape[0])
        phiD = wx.pop('phiD')
    assert tab.shape[0] == phiD.shape[0], (tab.shape, phiD.shape)
    print(f'{len(classes)} classes, {len(W)} windows, depth {depth}, K {tab.shape[0]}, D {D} ({time.time() - t0:.0f}s)',
          flush=True)
    wl = np.zeros(1 << 18, dtype=np.uint8)
    for code in map(int, W):
        l, m, r = S.window_letters(code)
        wl[(l << 12) | (m << 6) | r] = 1
    extra = []
    with tempfile.TemporaryDirectory(dir=os.environ.get('TMPDIR')) as td:
        fw, ft, fp, fb = (os.path.join(td, x) for x in ('wl.bin', 'tab.bin', 'phi.bin', 'bx.bin'))
        wl.tofile(fw)
        with open(ft, 'wb') as fh:
            np.array([tab.shape[0]], dtype=np.int32).tofile(fh)
            tab.astype(np.int32).tofile(fh)
        with open(fp, 'wb') as fh:
            np.array([D], dtype=np.int64).tofile(fh)
            phiD.astype(np.int64).tofile(fh)
        if os.environ.get('BONUS_CLASSES'):
            b = int(os.environ.get('BONUS_SCALE', '1'))
            bx = np.unique(pairwin.canon_table()[[int(x, 16) for x in os.environ['BONUS_CLASSES'].split(',')]])
            canon = pairwin.canon_table()
            bmap = np.zeros(1 << 18, dtype=np.uint8)
            for code in map(int, W):
                if canon[code] in bx:
                    l, m, r = S.window_letters(code)
                    bmap[(l << 12) | (m << 6) | r] = 1
            bmap.tofile(fb)
            extra = [fb, str(b)]
            print(f'BONUS: b chi + 1 on {int(bmap.sum())} windows (scale {b}; classes {",".join(hex(int(x)) for x in bx)})',
                  flush=True)
        env = dict(os.environ)
        if coupled:
            fx = os.path.join(td, 'wx.bin')
            wx['WX'].tofile(fx)
            env['IMPLICIT_WX'] = fx
            print(f'coupled: per-window weights on {len(W)} windows (eta {wx["eta"]}, coupling {wx["names"]})', flush=True)
        p = subprocess.run([binary(), fw, ft, fp, str(maxsw), *extra], capture_output=False, text=True, env=env)
    print(f'implicit_bf exit {p.returncode} ({time.time() - t0:.0f}s)', flush=True)
    sys.exit(p.returncode)


if __name__ == '__main__':
    main()

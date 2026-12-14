"""[WS] W.6, the proximity spectrum, against vacuum (2026-12-13).

[WS def:proximity]: rho(c) is the least distance between a window of class c and a window of the sector Y*
(the 165 classes) in a period-two configuration.  The all-dead window (class 0x00000, vacuum) is one of the
165, so every class that can sit near empty space has small rho.  For each class (default: the genuine
classes outside the 165, results/local/genuine_classes.json) and each offset l = 1, 2, ..., LMAX, ask the
torus SAT (search/genuine_classes.py's lattice solver) for a configuration whose window at the origin is the
class's representative and whose window centred l columns to the right is all dead in both generations.
A model is a doubly periodic configuration, so rho(c) <= l exactly (rho_vac).  From the model also read the
least Chebyshev distance between a window of class c and any window of the 165 (rho_165 <= rho_vac).

TARGET=G (2026-12-13): the window l columns right must lie in G, the 134 ground-state classes (the 165 minus the 31
charged classes, which never occur at density 1/2; vacuum is one of them), and rho_165 is read against G.
usage: [TARGET=vac|G] [LMAX=6] [BUDGET=20000] python3 search/proximity_vacuum.py OUT.json RxC[sS] [RxC[sS] ...]"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'src'))
sys.path.insert(0, HERE)
from gol_density import pairwin  # noqa: E402
from genuine_classes import lattice_solver  # noqa: E402

LMAX = int(os.environ.get('LMAX', '6'))
TARGET = os.environ.get('TARGET', 'vac')   # vac: an all-dead window; G: a window of the 134 ground-state classes
Gcodes = []
BUDGET = int(os.environ.get('BUDGET', '20000'))
ROOT = os.path.join(HERE, '..')


def window_grid(R, C, shear, x, mdl, can):
    """class of the window centred at every cell (r, c)"""
    A = np.array([[int(x[(r, c, 0)] in mdl) for c in range(C)] for r in range(R)])
    B = np.array([[int(x[(r, c, 1)] in mdl) for c in range(C)] for r in range(R)])
    out = np.zeros((R, C), dtype=np.int64)
    for r in range(R):
        for c in range(C):
            code = 0
            for (i, j, t) in pairwin.PAIR:
                q, r0 = divmod(r + j, R)
                G = A if t == 0 else B
                if G[r0][(c + i - q * shear) % C]:
                    code |= 1 << pairwin.bit_index(i, j, t)
            out[r, c] = can[code]
    return out


def torus_dist(R, C, shear, p, q):
    """Chebyshev distance between cells p, q on the sheared torus (over a few lattice translates)"""
    best = 10 ** 9
    for a in (-1, 0, 1):
        for b in (-2, -1, 0, 1, 2):
            dr = q[0] - p[0] + a * R
            dc = q[1] - p[1] - a * shear + b * C
            best = min(best, max(abs(dr), abs(dc)))
    return best


def main(out, *lats):
    can = pairwin.canon_table()
    Y = set(int(c) for c in json.load(open(os.path.join(ROOT, 'runs/strip-eps3-A3x3/union_A3x3_eps3_classes.json'))))
    Y = {int(can[c]) for c in Y}
    gen = [int(k) for k in json.load(open(os.path.join(ROOT, 'results/local/genuine_classes.json')))['seen']]
    global Gcodes
    charged = [int(x, 16) for x in json.load(open(os.path.join(ROOT, 'hpc/units/112_strip_kappa_A3x3_charged31.json')))['params']['bonus_classes'].split(',')]
    G = sorted(Y - {int(can[c]) for c in charged})
    Gcodes = [int(w) for w in np.intersect1d(pairwin.class_members(G), np.flatnonzero(pairwin.admissible_table()))]
    print(f'target {TARGET}: G has {len(G)} classes, {len(Gcodes)} windows', flush=True)
    if TARGET == 'G':
        Y = set(G)
    todo = sorted(set(gen) - Y)
    res = {}
    if os.path.exists(out):
        res = {int(k): v for k, v in json.load(open(out))['classes'].items()}
    print(f'{len(todo)} genuine classes outside the 165; {len(res)} done', flush=True)
    t00 = time.time()
    for lat in lats:
        R, rest = lat.split('x')
        C, shear = (rest.split('s') + ['0'])[:2]
        R, C, shear = int(R), int(C), int(shear)
        t0 = time.time()
        s, x, origin, cell = lattice_solver(R, C, shear)
        X = lambda r, c, t: x[cell(r, c) + (t,)]   # noqa: E731
        sel = {}
        if TARGET == 'G':
            # (2026-12-13) the window centred l columns right lies in G (the 134 ground-state classes): selector
            # sel[l] -> OR_w y_w, y_w -> the 18 literals of the code w
            nv = s.nof_vars() + 1
            for ell in range(1, LMAX + 1):
                sel[ell] = nv; nv += 1
                ys = []
                for w in Gcodes:
                    y = nv; nv += 1
                    ys.append(y)
                    for (i, j, t) in pairwin.PAIR:
                        v = X(j, ell + i, t)
                        s.add_clause([-y, v if (w >> pairwin.bit_index(i, j, t)) & 1 else -v])
                s.add_clause([-sel[ell]] + ys)
        nfound = 0

        def save():
            json.dump({'note': '[WS] W.6: upper bounds on the distance of genuine outside classes to the target '
                               f'({TARGET}: vac = an all-dead window; G = a window of the 134 ground-state classes) and '
                               'to any window of the target set, from torus configurations (search/proximity_vacuum.py)',
                       'target': TARGET, 'outside_genuine': len(todo),
                       'classes': {str(k): v for k, v in sorted(res.items())}}, open(out, 'w'))
        for nq, rep in enumerate(todo):
            if nq % 100 == 99:
                save()
                print(f'  {lat}: {nq + 1}/{len(todo)} classes tried, {nfound} new ({time.time() - t0:.0f}s)', flush=True)
            if rep in res and res[rep]['rho_vac'] <= 1:
                continue
            assum0 = [(v if (rep >> b) & 1 else -v) for b, v in origin]
            prev = res.get(rep, {}).get('rho_vac', 10 ** 9)
            for ell in range(1, min(LMAX, prev - 1, C // 2 - 1) + 1):
                dead = [sel[ell]] if TARGET == 'G' else [-X(j, ell + i, t) for (i, j, t) in pairwin.PAIR]
                s.conf_budget(BUDGET)
                ok = s.solve_limited(assumptions=assum0 + dead)
                if ok:
                    mdl = set(v for v in s.get_model() if v > 0)
                    G = window_grid(R, C, shear, x, mdl, can)
                    pc = list(zip(*np.nonzero(G == rep)))
                    py = list(zip(*np.nonzero(np.isin(G, list(Y)))))
                    d165 = min(torus_dist(R, C, shear, p, q) for p in pc for q in py)
                    res[rep] = dict(rho_vac=ell, rho_165=int(d165), lattice=lat)
                    nfound += 1
                    break
        s.delete()
        hist = np.bincount([v['rho_vac'] for v in res.values()], minlength=LMAX + 1)
        h165 = np.bincount([v['rho_165'] for v in res.values()], minlength=LMAX + 1)
        print(f'{lat}: {nfound} new; {len(res)}/{len(todo)} classes with rho_vac <= {LMAX}; rho_vac histogram '
              f'{hist.tolist()}; rho_165 {h165.tolist()} ({time.time() - t0:.0f}s, total {time.time() - t00:.0f}s)',
              flush=True)
        save()


if __name__ == '__main__':
    main(*sys.argv[1:])

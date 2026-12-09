"""Roadmap F.1 (2026-12-09), [SR def:kappa]: the defect cost kappa_A(c) of a window class c relative to
a certified sector A: the largest t >= 0 such that the window set A + c has an eta = 0 strip
certificate on the depth-d extension skeleton of A + c for the modified excess
chi(e) + t [the window read at e lies in class c].  kappa > 0: every configuration of A + c whose
windows lie in c with frequency f has average excess <= -kappa f (c is a costly defect); kappa = 0:
an A4 candidate or a zero-cost junction the skeleton cannot charge; t at its cap: no configuration
of A + c uses c (the skeleton prunes it).  Floating LP (HiGHS IPM); the value is an estimate, not a
certificate.
usage: [DEPTH=4] [TMAX=4] python3 search/strip_defect_cost.py OUT.jsonl BASE_CLASSES.json CLASS_HEX [...]"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


def letters_of(codes):
    out = set()
    for code in map(int, codes):
        l, m, r = S.window_letters(code)
        out.add((l << 12) | (m << 6) | r)
    return out


def kappa(base, c, depth, tmax):
    t0 = time.time()
    adm = np.flatnonzero(pairwin.admissible_table())
    W = np.intersect1d(pairwin.class_members(base + [c]), adm)
    Wc = np.intersect1d(pairwin.class_members([c]), adm)
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    PA = S.build_product_arrays(W, sk)
    TOP, BOT = S._topbot()
    m, n = PA.nedges, PA.nverts
    step = PA.kind == 0
    term = ~step
    hasx = step & (PA.chi != 127)
    # the window read at a checked step edge: (left, middle) letters of its source vertex, and c
    trip = (PA.va[PA.src].astype(np.int64) << 12) | (PA.vb[PA.src].astype(np.int64) << 6) | PA.c.astype(np.int64)
    inW = np.isin(trip, np.fromiter(letters_of(W), dtype=np.int64))
    assert inW[hasx].all(), 'window decoding of product edges failed'
    inc = hasx & np.isin(trip, np.fromiter(letters_of(Wc), dtype=np.int64))
    gt, gb = TOP[PA.c], BOT[PA.c]
    keys_phi = np.unique(np.concatenate([PA.k[step].astype(np.int64) * 16 + gt[step], PA.kk[step].astype(np.int64) * 16 + gb[step]]))
    keys_psi = np.unique(np.concatenate([PA.k[term], PA.kk[term]]).astype(np.int64))
    # columns: 0 t, 1 C, 2.. h, phi, psi
    o_h, o_phi = 2, 2 + n
    o_psi = o_phi + len(keys_phi)
    nvar = o_psi + len(keys_psi)
    colp = lambda a, g: o_phi + np.searchsorted(keys_phi, a.astype(np.int64) * 16 + g)   # noqa: E731
    colq = lambda a: o_psi + np.searchsorted(keys_psi, a.astype(np.int64))              # noqa: E731
    e = np.arange(m)
    rows, cols, vals = [e, e], [o_h + PA.dst, o_h + PA.src], [np.ones(m), -np.ones(m)]
    es, et, ec = e[step], e[term], e[inc]
    rows += [es, es, et, et, ec]
    cols += [colp(PA.kk[step], gb[step]), colp(PA.k[step], gt[step]), colq(PA.kk[term]), colq(PA.k[term]),
             np.zeros(len(ec), dtype=np.int64)]
    vals += [-np.ones(len(es)), np.ones(len(es)), -np.ones(len(et)), np.ones(len(et)), np.ones(len(ec))]
    rows.append(np.array([m, m])); cols.append(np.array([o_h + 1, 1])); vals.append(np.array([-1.0, -1.0]))
    A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(m + 1, nvar))
    rhs = np.concatenate([np.where(hasx, -PA.chi.astype(np.float64), 0.0), [0.0]])
    lo, hi = np.full(nvar, -1e3), np.full(nvar, 1e3)
    lo[o_h] = hi[o_h] = 0.0
    lo[0], hi[0] = 0.0, tmax
    lo[1], hi[1] = 0.0, 1e3
    cvec = np.zeros(nvar)
    cvec[0] = -1.0
    cvec[1] = 1e-6
    res = S._linprog(cvec, A, rhs, lo, hi, 'highspy-ipm')
    t = float(res.x[0]) if res.status == 0 else None
    return {'class': f'0x{c:05x}', 'nbase': len(base), 'depth': depth, 'nwin': int(len(W)), 'nwin_c': int(len(Wc)),
            'K': int(sk.K), 'vertices': int(n), 'edges': int(m), 'edges_c': int(inc.sum()),
            'status': res.message, 'kappa': t, 'capped': t is not None and t > tmax - 1e-6,
            'seconds': round(time.time() - t0)}


def main(out, base_json, *classes):
    depth = int(os.environ.get('DEPTH', '4'))
    tmax = float(os.environ.get('TMAX', '4'))
    base = [int(r) for r in json.load(open(base_json))]
    for x in classes:
        rec = kappa(base, int(x, 16), depth, tmax)
        print(json.dumps(rec), flush=True)
        with open(out, 'a') as f:
            f.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main(*sys.argv[1:])

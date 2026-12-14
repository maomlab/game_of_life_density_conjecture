"""[WS] E.4 prototype (2026-12-13): oracle row generation for the plain strip certificate LP.

eps3 solves phase 1 on every folded row only to find a candidate set (unit 112: 3.37 M of 504 M rows), then
certifies by phase 2 on that set.  Here phase 1 is replaced by pricing: start from a warm letter table phi,
find the cycles of the product with mean of w_phi above eta (Howard's policy iteration, csrc/pos_cycles.c,
every policy cycle above the level at once), add their edges to the restricted LP, re-solve it (HiGHS
interior point without crossover, a central point), and repeat until no cycle prices out.  Measures: rounds,
the final row set |C| against all cycle edges, and the effect of the warm start.

  WARM=zero          phi = 0
  WARM=lift:D0       the optimal depth-D0 table, lifted along the joint run E_DEPTH x E_D0 [WS prop:lift]
                     (the skeleton is then the joint run; its K is reported)

usage: [BASE_CLASSES=...] [DEPTH=4] [WARM=lift:3] [ETA=0] [TOL=1e-9] [MAXIT=200] python3 search/strip_rowgen.py"""
import json
import os
import subprocess
import sys
import tempfile
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, os.path.join(ROOT, 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

t0 = time.time()
base = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', os.path.join(ROOT, 'hpc/units/data/S69_classes.json'))))]
DEPTH = int(os.environ.get('DEPTH', '4'))
WARM = os.environ.get('WARM', 'zero')
ETA = float(os.environ.get('ETA', '0'))
TOL = float(os.environ.get('TOL', '1e-9'))
MAXIT = int(os.environ.get('MAXIT', '200'))
BOUND = float(os.environ.get('PHI_BOUND', '50'))
DELTA = float(os.environ.get('DELTA', '0.05'))     # near-tight edges added per round
NADD = int(os.environ.get('NADD', '20000'))
BOX = float(os.environ.get('BOX', '0.5'))          # boxstep trust region on the free keys (0: none)
W = np.intersect1d(pairwin.class_members(base), np.flatnonzero(pairwin.admissible_table()))
TOP, BOT = S._topbot()


def cycle_edges(PA):
    G = sp.csr_matrix((np.ones(PA.nedges), (PA.src, PA.dst)), shape=(PA.nverts, PA.nverts))
    _, lab = connected_components(G, directed=True, connection='strong')
    sz = np.bincount(lab)
    keep = (lab[PA.src] == lab[PA.dst]) & ((sz[lab[PA.src]] > 1) | (PA.src == PA.dst))
    return np.flatnonzero(keep)


def solve_lp(PA, E, phi_fixed=None, box=0.0, method='highspy-ipm'):
    """min eta on the rows E (keys of E free in [-BOUND, BOUND]); returns eta, phi (K x 16 with the free keys
    replaced), the row duals"""
    k, kk, c = PA.k[E].astype(np.int64), PA.kk[E].astype(np.int64), PA.c[E]
    gt, gb = TOP[c].astype(np.int64), BOT[c].astype(np.int64)
    chi = PA.chi[E].astype(float)
    vs = np.unique(np.concatenate([PA.src[E], PA.dst[E]]))
    keys = np.unique(np.concatenate([k * 16 + gt, kk * 16 + gb]))
    nh, m = len(vs), len(E)
    r = np.arange(m)
    hc = lambda v: 1 + np.searchsorted(vs, v)                          # noqa: E731
    pc = lambda a, g: 1 + nh + np.searchsorted(keys, a * 16 + g)       # noqa: E731
    A = sp.csr_matrix((np.concatenate([np.ones(m), -np.ones(m), -np.ones(m), np.ones(m), -np.ones(m)]),
                       (np.concatenate([r] * 5),
                        np.concatenate([hc(PA.dst[E]), hc(PA.src[E]), pc(kk, gb), pc(k, gt), np.zeros(m, dtype=np.int64)]))),
                      shape=(m, 1 + nh + len(keys)))
    cvec = np.zeros(A.shape[1]); cvec[0] = 1.0
    lo = np.concatenate([[-1.0], np.full(nh, -1e6), np.full(len(keys), -BOUND)])
    hi = np.concatenate([[1.0], np.full(nh, 1e6), np.full(len(keys), BOUND)])
    if box > 0:                                   # boxstep: |phi - center| <= box on the free keys
        cen = phi_fixed[keys // 16, keys % 16]
        lo[1 + nh:] = np.maximum(lo[1 + nh:], cen - box)
        hi[1 + nh:] = np.minimum(hi[1 + nh:], cen + box)
    res = S._linprog(cvec, A.tocsr(), -chi, lo, hi, method)
    x = np.asarray(res.x)
    phi = phi_fixed.copy()
    phi[keys // 16, keys % 16] = x[1 + nh:]
    return float(x[0]), phi, len(keys)


def oracle(PA, E, phi, td):
    """max cycle mean of w_phi on the cycle edges, the policy-cycle edges above ETA + TOL, and the near-tight
    edges (reduced cost >= -DELTA under Howard's mean and bias) of vertices whose mean exceeds ETA + TOL"""
    k, kk, c = PA.k[E].astype(np.int64), PA.kk[E].astype(np.int64), PA.c[E]
    w = PA.chi[E].astype(float) + phi[k, TOP[c]] - phi[kk, BOT[c]]
    fi, fo, feh = (os.path.join(td, x) for x in ('g.bin', 'cyc.bin', 'eh.bin'))
    with open(fi, 'wb') as fh:
        np.array([PA.nverts, len(E)], dtype=np.int64).tofile(fh)
        PA.src[E].astype(np.int32).tofile(fh)
        PA.dst[E].astype(np.int32).tofile(fh)
        w.astype(np.float64).tofile(fh)
    out = subprocess.run([exe, fi, fo, repr(ETA), repr(TOL), feh], check=True, capture_output=True, text=True).stdout.split()
    mx, ncyc, iters = float(out[0]), int(out[1]), int(out[2])
    ids = np.fromfile(fo, dtype=np.int64)[1:]
    eh = np.fromfile(feh, dtype=np.float64)
    eta_v, h_v = eh[:PA.nverts], eh[PA.nverts:]
    s_, t_ = PA.src[E], PA.dst[E]
    red = w - eta_v[s_] + h_v[t_] - h_v[s_]
    near = np.flatnonzero((eta_v[s_] > ETA + TOL) & (np.abs(eta_v[t_] - eta_v[s_]) < 1e-9) & (red >= -DELTA))
    if len(near) > NADD:
        near = near[np.argsort(-red[near])[:NADD]]
    return mx, ncyc, iters, np.union1d(ids, near)


src = os.path.join(ROOT, 'csrc', 'pos_cycles.c')
exe = os.path.join(ROOT, 'bin', 'pos_cycles')
if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
    subprocess.run(['cc', '-O3', '-o', exe, src], check=True)

sk = S.product_skeleton(S.extension_skeleton(W, DEPTH, 'up'), S.extension_skeleton(W, DEPTH, 'down'))
S.skeleton_table(sk)
if WARM.startswith('lift:'):
    D0 = int(WARM.split(':')[1])
    sk0 = S.product_skeleton(S.extension_skeleton(W, D0, 'up'), S.extension_skeleton(W, D0, 'down'))
    S.skeleton_table(sk0)
    PA0 = S.build_product_arrays(W, sk0)
    E0 = cycle_edges(PA0)
    eta0, phi0, _ = solve_lp(PA0, E0, np.zeros((sk0.K, 16)), method='highspy-ipm')
    print(f'warm start: depth {D0} LP eta {eta0:.9f} on {len(E0)} cycle edges ({time.time() - t0:.0f}s)', flush=True)
    Kd = sk.K
    sk = S.product_skeleton(sk, sk0)
    S.skeleton_table(sk)
    pi = np.array([s[1] if s != S.DEAD else 0 for s in sk.states], dtype=np.int64)
    phi = phi0[pi]
    print(f'joint run E{DEPTH} x E{D0}: K {sk.K} (E{DEPTH} alone: {Kd})', flush=True)
else:
    phi = np.zeros((sk.K, 16))
PA = S.build_product_arrays(W, sk)
E = cycle_edges(PA)
print(f'{len(base)} classes, depth {DEPTH}, K {sk.K}: {PA.nverts} vertices, {len(E)} cycle edges ({time.time() - t0:.0f}s)', flush=True)
C = np.zeros(0, dtype=np.int64)
box = BOX
best_phi, best_mx = phi, None
with tempfile.TemporaryDirectory() as td:
    for it in range(MAXIT):
        mx, ncyc, hit, ids = oracle(PA, E, phi, td)
        new = np.setdiff1d(ids, C)
        if best_mx is None or mx < best_mx - 1e-12:
            step = 'serious' if best_mx is not None else 'start'
            best_phi, best_mx = phi, mx
            box = min(box * 2, BOUND) if BOX else 0
        else:
            step = 'null'
            box = max(box / 2, 1e-4) if BOX else 0
        print(f'round {it}: max cycle mean {mx:.3e} ({step}; best {best_mx:.3e}; {hit} Howard its); {ncyc} policy cycles; '
              f'{len(new)} new rows; |C| {len(C)}; box {box:.3g} ({time.time() - t0:.0f}s)', flush=True)
        if best_mx <= ETA + TOL:
            break
        if not len(new) and step == 'null' and box <= 1e-4:
            break
        C = np.union1d(C, new)
        eta_c, phi, nkeys = solve_lp(PA, E[C], best_phi, box=box)
        print(f'  restricted LP: {len(C)} rows, {nkeys} free keys, eta {eta_c:.3e}', flush=True)
print(f'done: |C| {len(C)} of {len(E)} cycle edges ({100 * len(C) / len(E):.2f} %), best max cycle mean {best_mx:.3e} '
      f'({time.time() - t0:.0f}s)', flush=True)

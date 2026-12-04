"""A local correction of the still-life rule that proves HB for rotor-free sets? (ROADMAP 0.5; 2026-12-03)

Look for psi, an edge function of a local window (both generations), such that phi = phi1 + psi has
values in [-1, 1] on every edge and div phi >= q at every cell that is not a rotor (rotors carry no
condition).  Summing over a rotor-free Q then gives HB for Q.  This script fits psi by LP on data:
every period-2 orbit on the tori with <= 30 cells (and the 12 density-1/2 kinds).  Feasibility on
the data is necessary; a rule found here must then be verified on all consistent patches.
Windows (WIN): '3x4' = the 3 x 4 block of phi1 around the edge, both generations (24 bits);
'plus2' = the union of the 21-cell pluses of the two endpoints (26 cells, 52 bits).
usage (from search/): WIN=3x4 [SAVE=psi.txt] python3 hb_rotorfree_rule.py [NMAX]
       python3 hb_rotorfree_rule.py sample FILE   (pluses sampled by csrc/rotorfree_check)"""
import os
import sys
import time
from collections import defaultdict

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

import hb_p2_data_rule as D
import hb_repair as HR

WIN = os.environ.get('WIN', '3x4')
if WIN == '3x4':
    OFFS = [(dr, dc) for dr in (-1, 0, 1) for dc in (-1, 0, 1, 2)]
else:
    OFFS = [(dr, dc) for dr in (-1, 0, 1) for dc in range(-2, 4)] + \
           [(dr, dc) for dr in (-2, 2) for dc in range(-1, 3)]


def edge_codes(A, B):
    """Window codes of horizontal edges (r, c)-(r, c+1) and vertical edges (r, c)-(r+1, c) (the
    window transposed), as Python ints (cell state = 2 bits)."""
    st = (A + 2 * B).astype(object)
    R, C = A.shape
    cH = np.zeros((R, C), dtype=object)
    cV = np.zeros((R, C), dtype=object)
    for k, (dr, dc) in enumerate(OFFS):
        cH = cH + (np.roll(st, (-dr, -dc), (0, 1)) * (4 ** k))
        cV = cV + (np.roll(st, (-dc, -dr), (0, 1)) * (4 ** k))
    return cH, cV


def main(nmax=30):
    t0 = time.time()
    var = {}
    v = lambda code: var.setdefault(code, len(var))       # noqa: E731
    node_rows = {}                                         # (eH, eW, eS, eN, need) -> dedup
    edge_bounds = {}                                       # code -> (lo, hi) from phi1
    ncfg = 0
    for A, B in D.configs(nmax):
        ncfg += 1
        S, q, H, V, div = HR.charges(A, B)
        rot = (A != B)
        cH, cV = edge_codes(A, B)
        R, C = A.shape
        for r in range(R):
            for c in range(C):
                for code, phi in ((cH[r, c], H[r, c]), (cV[r, c], V[r, c])):
                    lo, hi = edge_bounds.get(code, (-1 - phi, 1 - phi))
                    edge_bounds[code] = (max(lo, -1 - phi), min(hi, 1 - phi))
                if rot[r, c]:
                    continue
                need = int(q[r, c] - div[r, c])            # div psi >= need
                if need <= -4:                             # psi in [-2, 2] per edge sum can't break it... keep anyway
                    pass
                key = (v(cH[r, c]), v(cH[r, (c - 1) % C]), v(cV[r, c]), v(cV[(r - 1) % R, c]))
                node_rows[key] = max(node_rows.get(key, -99), need)
    print(f"{ncfg} configurations, {len(var)} edge windows, {len(node_rows)} distinct node conditions "
          f"({time.time() - t0:.0f}s)", flush=True)
    # variables psi(code) in [lo, hi]; constraint: psiE - psiW + psiS - psiN >= need
    rows, cols, vals, rhs = [], [], [], []
    for i, ((e, w, s, n), need) in enumerate(node_rows.items()):
        coef = defaultdict(float)
        coef[e] -= 1; coef[w] += 1; coef[s] -= 1; coef[n] += 1
        for j, x in coef.items():
            if x:
                rows.append(i); cols.append(j); vals.append(x)
        rhs.append(-need)
    nv = len(var)
    # minimize sum |psi|: psi = p - m
    Aub = sp.csr_matrix((vals, (rows, cols)), shape=(len(node_rows), nv))
    Aub = sp.hstack([Aub, -Aub]).tocsr()
    inv = {j: code for code, j in var.items()}
    bounds = []
    for j in range(nv):
        lo, hi = edge_bounds[inv[j]]
        bounds.append((0, max(hi, 0)))
    for j in range(nv):
        lo, hi = edge_bounds[inv[j]]
        bounds.append((0, max(-lo, 0)))
    infeasible_box = [inv[j] for j in range(nv) if edge_bounds[inv[j]][0] > edge_bounds[inv[j]][1]]
    if infeasible_box:
        print(f"  {len(infeasible_box)} windows occur with different phi1 values: window too small", flush=True)
    res = linprog(np.ones(2 * nv), A_ub=Aub, b_ub=np.array(rhs, float), bounds=bounds, method='highs')
    print(f"  LP: {res.message} ({time.time() - t0:.0f}s)", flush=True)
    if res.status == 0:
        psi = res.x[:nv] - res.x[nv:]
        nz = np.abs(psi) > 1e-9
        print(f"  a correction exists on the data: {int(nz.sum())} of {nv} windows carry flow; "
              f"values {sorted(set(np.round(psi[nz], 4)))[:12]}", flush=True)
        out = os.environ.get('SAVE')
        if out and WIN == '3x4':                   # input for csrc/rotorfree_check
            items = sorted((int(inv[j]), float(psi[j])) for j in range(nv) if nz[j])
            with open(out, 'w') as fh:
                fh.write(' '.join(str(int(x)) for x in HR.STILL) + '\n')
                fh.write(f"{len(items)}\n")
                for code, val in items:
                    fh.write(f"{code} {val:.6f}\n")
            print(f"  psi saved to {out}", flush=True)




def sample_lp(path):
    """LP feasibility on sampled pluses written by csrc/rotorfree_check (SAMPLE mode): every
    locally consistent plus, not just the realizable ones.  Infeasible => no 3 x 4 correction is
    valid on all locally consistent pluses."""
    t0 = time.time()
    var, bnd = {}, {}
    rows, cols, vals, rhs = [], [], [], []
    r = 0
    for ln in open(path):
        if not ln.startswith('P '):
            continue
        f = ln.split()
        need = int(f[1])
        idx = []
        for k in range(4):
            code, phi = int(f[2 + 2 * k]), int(f[3 + 2 * k])
            j = var.setdefault(code, len(var))
            bnd[j] = (-1 - phi, 1 - phi)
            idx.append(j)
        coef = defaultdict(float)
        coef[idx[0]] -= 1; coef[idx[1]] += 1; coef[idx[2]] -= 1; coef[idx[3]] += 1
        for j, x in coef.items():
            if x:
                rows.append(r); cols.append(j); vals.append(x)
        rhs.append(-need)
        r += 1
    nv = len(var)
    print(f"{r} sampled pluses, {nv} windows ({time.time() - t0:.0f}s)", flush=True)
    A = sp.csr_matrix((vals, (rows, cols)), shape=(r, nv))
    res = linprog(np.zeros(nv), A_ub=A, b_ub=np.array(rhs, float),
                  bounds=[bnd[j] for j in range(nv)], method=os.environ.get('METHOD', 'highs'))
    print(f"  LP feasibility: {res.message} ({time.time() - t0:.0f}s)", flush=True)
    return res.status


if __name__ == '__main__':
    if len(sys.argv) > 2 and sys.argv[1] == 'sample':
        sample_lp(sys.argv[2])
    else:
        main(int(sys.argv[1]) if len(sys.argv) > 1 else 30)

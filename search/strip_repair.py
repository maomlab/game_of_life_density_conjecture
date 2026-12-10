"""S.6b (2026-12-10): certify a union A' = A + new classes by local repair of A's exact certificate.

1. Skeleton of A' (depth DEPTH, times WORDS if set), product graph restricted to cycle edges.
2. phi of A' carried from A's exact table (first live partner along the joint run; strip_kappa_triage.carry).
3. csrc/repair_region.c: SPFA from 0 on the integer weights; on each positive cycle, free its uncertain
   letters (states without a unique live partner; all its letters if none), disable the edges reading
   them, go on.  Result: the freed letters Q and potentials h feasible on the other edges.
4. (stage 2) the LP on Q and the vertices near the disabled edges, everything else fixed.
usage: [DEPTH=4] python3 search/strip_repair.py OUT_PREFIX BASE_CLASSES.json BASE_CERT.npz NEW_CLASSES.json"""
import json
import os
import subprocess
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
import strip_kappa_triage as KT  # noqa: E402


def carry_full(T, T0, phiD0):
    """carry() plus, per new state, the number of live partners."""
    import collections
    rel = collections.defaultdict(set)
    seen, stack = {(0, 0)}, [(0, 0)]
    while stack:
        a, b = stack.pop()
        rel[a].add(b)
        for g in range(16):
            na = int(T[a, g])
            if na < 0:
                continue
            nb = int(T0[b, g]) if b >= 0 else -1
            if (na, nb) not in seen:
                seen.add((na, nb))
                stack.append((na, nb))
    phi = np.zeros((T.shape[0], 16), dtype=np.int64)
    nlive = np.zeros(T.shape[0], dtype=np.int64)
    for a, bs in rel.items():
        live = sorted(b for b in bs if b >= 0)
        if live:
            phi[a] = phiD0[live[0]]
        nlive[a] = len(live)
    return phi, nlive


def main(prefix, base_json, base_cert, new_json):
    t0 = time.time()
    log = lambda *a: print(f'[{time.time() - t0:7.0f}s]', *a, flush=True)  # noqa: E731
    depth = int(os.environ.get('DEPTH', '4'))
    base = [int(r) for r in json.load(open(base_json))]
    new = [int(r) for r in json.load(open(new_json))]
    z = np.load(base_cert)
    phiD0, D = z['phiD'].astype(np.int64), int(z['D'])
    adm = np.flatnonzero(pairwin.admissible_table())
    W0 = np.intersect1d(pairwin.class_members(base), adm)
    T0 = S.skeleton_table(S.product_skeleton(S.extension_skeleton(W0, depth, 'up'), S.extension_skeleton(W0, depth, 'down')))
    W = np.intersect1d(pairwin.class_members(sorted(set(base) | set(new))), adm)
    sk, T = KT.skel(W, depth)
    log(f'base K {T0.shape[0]}, new K {T.shape[0]}')
    phi, nlive = carry_full(T, T0, phiD0)
    log(f'carried: states with 0 / 1 / >1 live partners: {(nlive == 0).sum()} / {(nlive == 1).sum()} / {(nlive > 1).sum()}')
    PA = S.build_product_arrays(W, sk)
    n = PA.nverts
    st = np.flatnonzero(PA.kind == 0)
    s0, d0 = PA.src[st], PA.dst[st]
    _, lab = connected_components(sp.csr_matrix((np.ones(len(st)), (s0, d0)), shape=(n, n)), directed=True, connection='strong')
    sz = np.bincount(lab)
    st = st[(lab[s0] == lab[d0]) & ((sz[lab[s0]] > 1) | (s0 == d0))]
    TOP, BOT = S._topbot()
    src, dst, cc, k, kk, chi = PA.src[st], PA.dst[st], PA.c[st], PA.k[st], PA.kk[st], PA.chi[st]
    w = np.where(chi != 127, chi.astype(np.int64) * D, 0) - phi[kk, BOT[cc]] + phi[k, TOP[cc]]
    lt = (k.astype(np.int64) * 16 + TOP[cc]).astype(np.int32)
    lb = (kk.astype(np.int64) * 16 + BOT[cc]).astype(np.int32)
    nl = T.shape[0] * 16
    unc = np.repeat(nlive != 1, 16).astype(np.uint8)
    log(f'product: {n} vertices, {len(st)} cycle edges; uncertain letters {int(unc.sum())} of {nl}')
    fin, fout = prefix + '_rr_in.bin', prefix + '_rr_out.bin'
    with open(fin, 'wb') as fh:
        np.array([n, len(st), nl], dtype=np.int64).tofile(fh)
        src.astype(np.int32).tofile(fh); dst.astype(np.int32).tofile(fh); w.astype(np.int64).tofile(fh)
        lt.tofile(fh); lb.tofile(fh); unc.tofile(fh); np.zeros(n, dtype=np.int64).tofile(fh)
    exe = os.path.join(os.path.dirname(__file__), '..', 'bin', 'repair_region')
    r = subprocess.run([exe, fin, fout], capture_output=True, text=True)
    log('repair_region:', r.stdout.strip(), r.stderr.strip().splitlines()[-1:] if r.stderr else '')
    raw = open(fout, 'rb').read()
    nq = int(np.frombuffer(raw[:8], dtype=np.int64)[0])
    Q = np.frombuffer(raw[8:8 + 4 * nq], dtype=np.int32)
    hq = np.frombuffer(raw[8 + 4 * nq:], dtype=np.int64)
    qs = np.zeros(nl, dtype=bool); qs[Q] = True
    dis = qs[lt] | qs[lb]
    vreg = np.unique(np.concatenate([src[dis], dst[dis]]))
    near = np.isin(src, vreg) | np.isin(dst, vreg)
    log(f'freed letters {nq} on {len(np.unique(Q // 16))} states; disabled edges {int(dis.sum())}; region vertices {len(vreg)}; '
        f'LP rows (edges touching the region) {int(near.sum())} of {len(st)}')
    os.remove(fin)
    np.savez_compressed(prefix + '_repair.npz', Q=Q, h=hq, D=D, phi=phi, st=st, nlive=nlive)


if __name__ == '__main__':
    main(*sys.argv[1:])

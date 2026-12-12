"""F.0/F.2 (2026-12-12): decode a cooperating defect family X next to a base: short cycles of the depth-D
product of BASE + X through edges reading X, drawn as bands, and tested with csrc/band_genuine.c at their
horizontal period (window set BASE + X).  band_genuine's answer: 'genuine' = on a doubly periodic
configuration of density 1/2 (X would be an A4 family); 'not (cycle weight -w)' = on doubly periodic
configurations, the best of which has excess -w per vertical period (a real defect configuration);
'unreachable' = no doubly periodic configuration of that horizontal period contains the band.

usage: [NCYC=8 NCAND=200 PMAX=64 LOG2HC=25] python3 search/strip_family_decode.py DEPTH BASE.json HEX[,HEX...] OUT.txt"""
import json
import os
import subprocess
import sys
import tempfile

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import breadth_first_order, connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')


def main(depth, base_path, fam, out):
    depth = int(depth)
    ncyc = int(os.environ.get('NCYC', '8'))
    pmax = int(os.environ.get('PMAX', '64'))
    base = [int(c) for c in json.load(open(base_path))]
    X = [int(x, 16) for x in fam.split(',')]
    adm = np.flatnonzero(pairwin.admissible_table())
    canon = pairwin.canon_table()
    W = np.intersect1d(pairwin.class_members(base + X), adm)
    trip_cls = {}
    wl = np.zeros(1 << 18, dtype=np.uint8)
    for code in map(int, W):
        l, m, r = S.window_letters(code)
        t = (l << 12) | (m << 6) | r
        trip_cls[t] = int(canon[code])
        wl[t] = 1
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    S.skeleton_table(sk)
    PA = S.build_product_arrays(W, sk)
    n = PA.nverts
    st = np.flatnonzero(PA.kind == 0)
    s0, d0 = PA.src[st], PA.dst[st]
    _, lab = connected_components(sp.csr_matrix((np.ones(len(st)), (s0, d0)), shape=(n, n)),
                                  directed=True, connection='strong')
    sz = np.bincount(lab)
    st = st[(lab[s0] == lab[d0]) & ((sz[lab[s0]] > 1) | (s0 == d0))]
    src, dst, let = PA.src[st], PA.dst[st], PA.c[st]
    trip = (PA.va[src].astype(np.int64) << 12) | (PA.vb[src].astype(np.int64) << 6) | let.astype(np.int64)
    cls = np.array([trip_cls.get(int(t), -1) if ch != 127 else -1 for t, ch in zip(trip, PA.chi[st])])
    G = sp.csr_matrix((np.arange(1, len(st) + 1, dtype=np.float64), (src, dst)), shape=(n, n))
    xset = set(X)
    rng = np.random.default_rng(1)
    cand = np.flatnonzero(np.isin(cls, X))
    cand = rng.choice(cand, min(len(cand), int(os.environ.get('NCAND', '200'))), replace=False)
    cycles = {}
    for e in cand:
        order, pred = breadth_first_order(G, int(dst[e]), directed=True, return_predecessors=True)
        if pred[src[e]] < 0 and src[e] != dst[e]:
            continue
        eids, v = [int(e)], int(src[e])
        while v != int(dst[e]):
            u = int(pred[v])
            eids.append(int(G[u, v]) - 1)
            v = u
        eids = [eids[0]] + eids[1:][::-1]          # e, then the path dst[e] -> src[e] in order
        letters = [int(let[i]) for i in eids]
        # canonical rotation of the letter word
        p = len(letters)
        key = min(tuple(letters[i:] + letters[:i]) for i in range(p))
        reads = sorted({int(cls[i]) for i in eids if cls[i] in xset})
        cycles.setdefault(key, reads)
    lines = []
    for key, reads in sorted(cycles.items(), key=lambda kv: (-len(kv[1]), len(kv[0])))[:ncyc]:
        letters = list(key)
        p = len(letters)
        pic = S.band_picture(letters)
        chi = sum(S.chi_of_letter(d) for d in letters)
        res = []
        for mult in range(1, 4):
            q = p * mult
            if q < 3 or q > pmax:
                continue
            u = sum(S.top(letters[j % p]) << (4 * j) for j in range(q))
            v = sum(S.bot(letters[j % p]) << (4 * j) for j in range(q))
            exe = os.path.join(ROOT, 'bin', 'band_genuine' if q <= 32 else 'band_genuine_w2')
            with tempfile.TemporaryDirectory() as td:
                wf, qf = os.path.join(td, 'wl.bin'), os.path.join(td, 'q.txt')
                wl.tofile(wf)
                open(qf, 'w').write(f'{u:0{q}x} {v:0{q}x}\n')
                o = subprocess.run([exe, wf, str(q), qf], capture_output=True, text=True,
                                   env={**os.environ, 'BG_LOG2HC': os.environ.get('LOG2HC', '25')})
            ans = o.stdout.strip().split(' ', 2)[-1] if o.stdout.strip() else o.stderr.strip()[:80]
            res.append(f'p={q}: {ans}')
            if 'genuine' in ans and 'not' not in ans:
                break
        lines.append(f'family {fam} depth {depth} period {p} reads {",".join(f"{c:05x}" for c in reads)} '
                     f'middle-row excess {chi}\n  ' + '\n  '.join(pic) + '\n  ' + '; '.join(res))
        print(lines[-1], flush=True)
    with open(out, 'a') as f:
        f.write('\n'.join(lines) + '\n')


if __name__ == '__main__':
    main(*sys.argv[1:])

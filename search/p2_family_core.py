"""The de Bruijn graph of a translation family, restricted to the states on bi-infinite walks.

p2_glue_family.debruijn lists every edge (about 10^9 for |a| + |b| = 8, more than 64 GB); periodic
histories only use states with a live predecessor and successor, which fam_core.c finds with one
bit per state.  This builds the edges among those states, in the format of debruijn (src, dst, wt,
g, U, V, r), so p2_kappa_family_cert.py (CORE=1) runs unchanged on larger families.  Glue is
relative to the closed allowed set (logs/p2_glue_allowed_33.npy, written by p2_glue_cert.py).
usage: python3 p2_family_core.py A,B [A,B ...]   (run from search/; THREADS=8)"""
import os
import subprocess
import sys
import time
import numpy as np
from p2avg_lp import setup
from certlib import admissible_patterns

PAIR = [(i, j, t) for t in (0, 1) for j in (-1, 0, 1) for i in (-1, 0, 1)]
CACHE = 'logs/p2_glue_allowed_33.npy'
TABLES = 'logs/fam_core_tables_33.bin'


def tables():
    """W (= PAIR), ok and adm over the 2^18 pair-window codes; writes TABLES for fam_core.
    EXTRA_ALLOWED=file.npy adds window codes to the allowed set (A1)."""
    W, cons, _ = setup(3, 3)
    assert [tuple(q) for q in W] == PAIR
    adm = np.zeros(1 << 18, dtype=bool)
    adm[admissible_patterns(W, cons)] = True
    ok = np.zeros(1 << 18, dtype=bool)
    ok[np.load(CACHE)] = True
    if os.environ.get('EXTRA_ALLOWED'):      # e.g. logs/p2_allowed_A1_extra.npy: the A1 allowed set
        ok[np.load(os.environ['EXTRA_ALLOWED'])] = True
    assert (ok <= adm).all()
    if not os.path.exists(TABLES):
        adm.astype(np.uint8).tofile(TABLES)
    return W, ok, adm


def core_states(a, b, threads=None):
    if not os.path.exists('fam_core') or os.path.getmtime('fam_core') < os.path.getmtime('fam_core.c'):
        subprocess.run(['cc', '-O3', '-o', 'fam_core', 'fam_core.c', '-lpthread'], check=True)
    out = f'logs/fam_core_{a}{b}.u64'
    if not os.path.exists(out):
        threads = threads or int(os.environ.get('THREADS', '8'))
        subprocess.run(['./fam_core', str(a), str(b), TABLES, out, str(threads)], check=True)
    return np.fromfile(out, dtype=np.int64)


def window_codes(A, B, a, b, r):
    p = np.zeros(len(A), dtype=np.int64)
    for n, (wi, wj, t) in enumerate(PAIR):
        p |= (((A if t == 0 else B) >> (r + b * wi - a * wj)) & 1) << n
    return p


def debruijn_core(a, b, W, ok, adm, threads=None):
    r = abs(a) + abs(b)
    NB = 2 * r
    mask = (1 << NB) - 1
    S = np.sort(core_states(a, b, threads))
    offs = [b * di - a * dj for di in (-1, 0, 1) for dj in (-1, 0, 1) if (di, dj) != (0, 0)]
    Us, Vs = S & mask, S >> NB
    parts = []
    for u in (0, 1):
        for v in (0, 1):
            U, V = Us | (u << NB), Vs | (v << NB)
            good = np.ones(len(S), dtype=bool)
            for X, Y in ((U, V), (V, U)):
                cnt = sum((X >> (r + o)) & 1 for o in offs)
                c = (X >> r) & 1
                nxt = np.where(c == 1, (cnt == 2) | (cnt == 3), cnt == 3)
                good &= nxt == ((Y >> r) & 1).astype(bool)
            pa, pb = window_codes(U, V, a, b, r), window_codes(V, U, a, b, r)
            good &= adm[pa] & adm[pb]
            dst = (U >> 1) | ((V >> 1) << NB)
            i = np.minimum(np.searchsorted(S, dst), len(S) - 1)
            good &= S[i] == dst
            parts.append((S[good], dst[good], U[good], V[good], (~ok[pa[good]]).astype(np.int64) +
                          (~ok[pb[good]]).astype(np.int64)))
    src, dst, U, V, g = (np.concatenate([p[k] for p in parts]) for k in range(5))
    wt = ((U >> r) & 1) + ((V >> r) & 1)
    return src, dst, wt, g, U, V, r


def main():
    import p2_glue_family as pf
    from p2_kappa_glue import kappa_cycle
    t0 = time.time()
    W, ok, adm = tables()
    print(f"3x3: {int(ok.sum())} allowed of {int(adm.sum())} admissible windows", flush=True)
    for arg in sys.argv[1:]:
        a, b = (int(v) for v in arg.split(','))
        src, dst, wt, g, U, V, r = debruijn_core(a, b, W, ok, adm)
        G = pf.Graph(src, dst)
        kap, cyc = kappa_cycle(G, wt[G.e], g[G.e], 1)
        print(f"({a},{b}): {len(G.nodes)} states, {len(G.e)} edges on cycles; kappa* = {kap} "
              f"(minimizer period {len(cyc)}, glue {int(g[G.e[cyc]].sum())}, "
              f"deficit {int((1 - wt[G.e[cyc]]).sum())}) ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main()

"""Period-2 configurations with vertical period p: an exact 1-D problem along x.

A configuration invariant under the translation (0, p) is a bi-infinite sequence of columns of p
cells x 2 phases.  Its 3-column pieces are cyclic 3 x p words (p rows of 6 bits, every cyclic
triple of consecutive rows an admissible 3x3 pair window); a word is an edge from its left two
columns to its right two columns, with the density of its middle column and the glue windows
centred in it.  The densest such configuration is the densest cycle of this graph, and
    value  = max mean density  (an LP over circulations, solved through its dual potentials),
    kappa  = max mu with density + mu * phi <= 1/2 on every cycle (phi: glue windows per cell).
Restricting the glue windows to a motif set (CLASS, or MOTIFS=all for every glue window) gives the
same for configurations whose glue comes from those motifs.  Exact for this symmetry class (no
relaxation): value > 1/2 would be a counterexample.
Symmetry (SYM=1, default): vertical rotation by any number of rows, the left-right mirror, the
phase swap and the up-down flip act on the words (order 8p); one row per orbit, potentials
invariant except odd under the mirror (it exchanges the two sides), as in p2_thin_support.py.
usage: [SYM=0] [CLASS=0x..,..] [EXTRA_ALLOWED=file.npy] python3 p2_vperiod.py PMIN PMAX
       (run from search/)"""
import os
import sys
import time
import numpy as np
import scipy.sparse as sp
import highspy
from p2_family_core import tables
from p2_glue_vocab import canon_table
from p2_thin_colgen import row_codes, two
from p2_thin_support import mir6, pha6, mir4, pha4, per_row, flip


def rot(key, n, bits, t):
    m = (1 << (bits * n)) - 1
    return ((key << (bits * t)) | (key >> (bits * (n - t)))) & m if t else key


def images(key, n, bits):
    """(image, mirror?) for every element of rotations x mirror x phase x flip."""
    rowf = (mir6, pha6) if bits == 6 else (mir4, pha4)
    out = []
    for a in (0, 1):
        ka = per_row(key, n, bits, rowf[0]) if a else key
        for b in (0, 1):
            kb = per_row(ka, n, bits, rowf[1]) if b else ka
            for c in (0, 1):
                kc = flip(kb, n, bits) if c else kb
                for t in range(n):
                    out.append((rot(kc, n, bits, t), a))
    return out


def canon_sign(u, n, bits):
    """Canonical orbit code of each key and its sign (h odd under the mirror; 0 if forced)."""
    best, sign, conflict = None, None, None
    imgs = images(u, n, bits)
    best = np.min(np.stack([c for c, _ in imgs]), axis=0)
    sign = np.zeros(len(u), dtype=np.int64)
    conflict = np.zeros(len(u), dtype=bool)
    for c, a in imgs:
        sg = -1 if a else 1
        hit = c == best
        conflict |= hit & (sign == -sg)
        sign = np.where(hit & (sign == 0), sg, sign)
    sign[conflict] = 0
    return best, sign


def cyclic_words(good, p, sym=False):
    """All cyclic p-row words (as arrays of p row codes): extend from each starting row pair,
    keeping only prefixes whose last pair can still return to the starting pair in time."""
    a, b, c = np.nonzero(good)
    T = sp.csr_matrix((np.ones(len(a), dtype=np.float32), (a * 64 + b, b * 64 + c)), shape=(4096, 4096))
    reach = [np.eye(4096, dtype=bool)]                 # reach[m][u, v]: u -> v in exactly m steps
    Td = T.toarray()
    for m in range(1, p + 1):
        reach.append((Td @ reach[-1].astype(np.float32)) > 0)
    nxt = [np.flatnonzero(good[x // 64, x % 64]) for x in range(4096)]
    starts = np.flatnonzero(reach[p].diagonal())       # pairs on some cycle of length p
    out = []
    for s0 in range(0, len(starts), 256):
        st = starts[s0:s0 + 256]
        w = np.column_stack([st // 64, st % 64]).astype(np.int64)
        for t in range(p):                             # rows 2 .. p + 1
            last = w[:, -2] * 64 + w[:, -1]
            cnt = np.array([len(nxt[x]) for x in last])
            if cnt.sum() == 0:
                w = w[:0]
                break
            w = np.column_stack([np.repeat(w, cnt, axis=0), np.concatenate([nxt[x] for x in last])])
            u = w[:, -2] * 64 + w[:, -1]
            w = w[reach[p - 1 - t][u, w[:, 0] * 64 + w[:, 1]]]
        w = w[:, :p]
        if sym and len(w):
            wc = np.zeros(len(w), dtype=np.int64)
            for j in range(p):
                wc |= w[:, j] << (6 * j)
            best = np.min(np.stack([c for c, _ in images(wc, p, 6)]), axis=0)
            w = w[wc == best]
        out.append(w)
    return np.concatenate(out) if out else np.zeros((0, p), dtype=np.int64)


def solve(Lk, Rk, val, g, mode, p=None):
    uk, inv = np.unique(np.r_[Lk, Rk], return_inverse=True)
    N = len(Lk)
    if p is not None:                                  # symmetric potentials on key orbits
        cK, sK = canon_sign(uk, p, 4)
        ok_, col = np.unique(cK, return_inverse=True)
        n, sg, inv = len(ok_), sK[inv].astype(float), col[inv]
    else:
        n, sg = len(uk), np.ones(2 * N)
    r = np.arange(N)
    col0 = -np.ones(N) if mode == 'value' else g
    A = sp.csc_matrix((np.r_[col0, -sg[:N], sg[N:]],
                       (np.r_[r, r, r], np.r_[np.zeros(N, dtype=np.int64), 1 + inv[:N], 1 + inv[N:]])),
                      shape=(N, 1 + n))
    A.sum_duplicates()
    A.eliminate_zeros()
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm")
    h.setOptionValue("run_crossover", "off")
    h.setOptionValue("ipm_optimality_tolerance", 1e-10)
    inf = highspy.kHighsInf
    Lp = highspy.HighsLp()
    Lp.num_col_, Lp.num_row_ = 1 + n, N
    c = np.zeros(1 + n); c[0] = 1
    lo, hi = np.full(1 + n, -inf), np.full(1 + n, inf)
    if mode == 'value':
        Lp.sense_ = highspy.ObjSense.kMinimize
        rhs = -val
    else:
        lo[0], hi[0] = 0.0, 10.0
        Lp.sense_ = highspy.ObjSense.kMaximize
        rhs = 0.5 - val
    Lp.col_cost_, Lp.col_lower_, Lp.col_upper_ = c, lo, hi
    Lp.row_lower_, Lp.row_upper_ = np.full(N, -inf), rhs
    Lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    Lp.a_matrix_.start_, Lp.a_matrix_.index_ = A.indptr.astype(np.int32), A.indices.astype(np.int32)
    Lp.a_matrix_.value_ = A.data
    h.passModel(Lp)
    h.run()
    return h.getSolution().col_value[0]


def main():
    pmin, pmax = int(sys.argv[1]), int(sys.argv[2])
    W3, ok, adm = tables()
    if os.environ.get('EXTRA_ALLOWED'):                # e.g. logs/p2_allowed_A1_extra.npy
        ok = ok.copy()
        ok[np.load(os.environ['EXTRA_ALLOWED'])] = True
    canon = canon_table()
    code = row_codes()
    if os.environ.get('CLASS'):
        M = np.array(sorted(int(c, 16) for c in os.environ['CLASS'].split(',')))
        good = adm[code] & (ok[code] | np.isin(canon[code], M))
        name = f"{len(M)} motif classes"
    else:
        good = adm[code]
        name = "all glue"
    glue3 = adm[code] & ~ok[code]
    sym = os.environ.get('SYM', '1') == '1'
    for p in range(pmin, pmax + 1):
        t0 = time.time()
        w = cyclic_words(good, p, sym)
        val = 0.5 * (((w >> 1) & 1) + ((w >> 4) & 1)).sum(axis=1) / p
        g = sum(glue3[w[:, (j - 1) % p], w[:, j], w[:, (j + 1) % p]] for j in range(p)).astype(float) / p
        Lk = np.zeros(len(w), dtype=np.int64)
        Rk = np.zeros(len(w), dtype=np.int64)
        for j in range(p):
            Lk |= two(w[:, j], 0) << (4 * j)
            Rk |= two(w[:, j], 1) << (4 * j)
        v = solve(Lk, Rk, val, g, 'value', p if sym else None)
        msg = (f"vertical period {p} ({name}): {len(w)} cyclic 3x{p} words{' (orbits)' if sym else ''}; "
               f"max density {v:.6f}")
        if v <= 0.5 + 1e-7:
            kap = solve(Lk, Rk, val, g, 'kappa', p if sym else None)
            msg += f", kappa {kap:.6f} (1/{1 / kap:.2f})" if kap > 1e-9 else ", kappa 0"
        print(msg + f" ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main()

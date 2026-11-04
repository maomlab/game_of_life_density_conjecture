"""The full 3 x k thin-window period-2 LP solved directly, and the glue classes (up to the 16
symmetries) that carry mass in its optimal pseudo-measure (row duals of the interior-point
solution, which lies in the relative interior of the optimal face).  Writes
logs/thin_support_3K.json: [class, mass] by decreasing mass.

Symmetry (SYM=1, default): the LP is invariant under the left-right mirror, the phase swap and the
up-down flip (for even k the density is read as the mean of the two middle rows, which has the
same expectation in every vertically consistent pseudo-measure).  Averaging a certificate
over this group keeps it valid, so one constraint per orbit of words suffices, with h_H odd under
the mirror (it exchanges L and R) and h_V odd under the flip (it exchanges B and T), even
otherwise; a key fixed by an element of sign -1 has h = 0.  About 8x fewer rows.
usage: [SYM=0] python3 p2_thin_support.py K   (run from search/)"""
import json
import os
import sys
import time
import numpy as np
import scipy.sparse as sp
import highspy
from p2_family_core import tables
from p2_glue_vocab import canon_table
from p2_thin_colgen import row_codes, words_of, lp_keys


def mir6(r):            # row of 3 cells x 2 phases (bit i + 3t): columns 0 <-> 2
    return (r & 0b010010) | ((r & 0b001001) << 2) | ((r & 0b100100) >> 2)


def pha6(r):            # phases 0 <-> 1
    return (r >> 3) | ((r & 7) << 3)


def mir4(x):            # 2-column row (bits a0, b0, a1, b1): a <-> b
    return ((x & 0b0101) << 1) | ((x & 0b1010) >> 1)


def pha4(x):
    return (x >> 2) | ((x & 3) << 2)


def per_row(key, n, bits, f):
    m = (1 << bits) - 1
    out = np.zeros_like(key)
    for j in range(n):
        out |= f((key >> (bits * j)) & m) << (bits * j)
    return out


def flip(key, n, bits):
    m = (1 << bits) - 1
    out = np.zeros_like(key)
    for j in range(n):
        out |= ((key >> (bits * j)) & m) << (bits * (n - 1 - j))
    return out


def group(k):
    """Elements as (mirror, phase, flip)."""
    return [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]


def act(key, n, bits, g):
    rowf = (mir6, pha6) if bits == 6 else (mir4, pha4)
    if g[0]:
        key = per_row(key, n, bits, rowf[0])
    if g[1]:
        key = per_row(key, n, bits, rowf[1])
    if g[2]:
        key = flip(key, n, bits)
    return key


def canon_keys(u, n, bits, k, odd_under):
    """Canonical orbit code and sign of each key; sign 0 if the key is forced to h = 0."""
    imgs = []
    for g in group(k):
        s = -1 if g[odd_under] else 1
        imgs.append((act(u, n, bits, g), s))
    codes = np.stack([c for c, _ in imgs])
    best = codes.min(axis=0)
    sign = np.zeros(len(u), dtype=np.int64)
    conflict = np.zeros(len(u), dtype=bool)
    for c, s in imgs:
        hit = c == best
        conflict |= hit & (sign == -s)
        sign = np.where(hit & (sign == 0), s, sign)
    sign[conflict] = 0
    return best, sign


def orbit_reps(good, k, chunk=1 << 21):
    """One word per orbit, extending the (k-1)-row words by a last row in chunks."""
    pre = words_of(good, k - 1).astype(np.int8)
    nxt = [np.flatnonzero(good[a // 64, a % 64]) for a in range(4096)]
    reps, nall = [], 0
    for s0 in range(0, len(pre), chunk):
        w = pre[s0:s0 + chunk].astype(np.int64)
        last = w[:, -2] * 64 + w[:, -1]
        cnt = np.array([len(nxt[a]) for a in last])
        w = np.column_stack([np.repeat(w, cnt, axis=0), np.concatenate([nxt[a] for a in last])])
        nall += len(w)
        wc = np.zeros(len(w), dtype=np.int64)
        for j in range(k):
            wc |= w[:, j] << (6 * j)
        best = wc.copy()
        for g in group(k)[1:]:
            best = np.minimum(best, act(wc, k, 6, g))
        reps.append(w[wc == best].astype(np.int8))
    return np.concatenate(reps).astype(np.int64), nall


def main():
    k = int(sys.argv[1])
    sym = os.environ.get('SYM', '1') == '1'
    W3, ok, adm = tables()
    canon = canon_table()
    per = json.load(open('logs/p2_glue_vocab.json'))
    crystal = set().union(*map(set, per.values()))
    code = row_codes()
    t0 = time.time()
    if sym:
        words, nall = orbit_reps(adm[code], k)
    else:
        words = words_of(adm[code], k)
        nall = len(words)
    N = len(words)
    oj = k // 2
    val = 0.5 * (((words[:, oj] >> 1) & 1) + ((words[:, oj] >> 4) & 1)).astype(float)
    if sym and k % 2 == 0:
        val = 0.5 * val + 0.25 * (((words[:, oj - 1] >> 1) & 1) + ((words[:, oj - 1] >> 4) & 1))
    L, R, T, B = lp_keys(words)
    uH, invH = np.unique(np.r_[L, R], return_inverse=True)
    uV, invV = np.unique(np.r_[T, B], return_inverse=True)
    del L, R, T, B
    if sym:
        cH, sH = canon_keys(uH, k, 4, k, 0)        # h_H odd under the mirror
        cV, sV = canon_keys(uV, k - 1, 6, k, 2)    # h_V odd under the flip
        oH, colH = np.unique(cH, return_inverse=True)
        oV, colV = np.unique(cV, return_inverse=True)
        nH, nV = len(oH), len(oV)
        sgnH, colH = sH[invH], colH[invH]
        sgnV, colV = sV[invV], colV[invV]
    else:
        nH, nV = len(uH), len(uV)
        sgnH, colH = np.ones(2 * N), invH
        sgnV, colV = np.ones(2 * N), invV
    nv = 1 + nH + nV
    r = np.arange(N)
    A = sp.csc_matrix((np.r_[-np.ones(N), -sgnH[:N], sgnH[N:], sgnV[:N], -sgnV[N:]].astype(float),
                       (np.r_[r, r, r, r, r],
                        np.r_[np.zeros(N, dtype=np.int64), 1 + colH[:N], 1 + colH[N:],
                              1 + nH + colV[:N], 1 + nH + colV[N:]])), shape=(N, nv))
    A.sum_duplicates()
    A.eliminate_zeros()
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm")
    h.setOptionValue("run_crossover", "off")
    h.setOptionValue("ipm_optimality_tolerance", 1e-10)
    inf = highspy.kHighsInf
    Lp = highspy.HighsLp()
    Lp.num_col_, Lp.num_row_ = nv, N
    c = np.zeros(nv); c[0] = 1
    Lp.col_cost_, Lp.col_lower_, Lp.col_upper_ = c, np.full(nv, -inf), np.full(nv, inf)
    Lp.row_lower_, Lp.row_upper_ = np.full(N, -inf), -val
    Lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    Lp.a_matrix_.start_, Lp.a_matrix_.index_ = A.indptr.astype(np.int32), A.indices.astype(np.int32)
    Lp.a_matrix_.value_ = A.data
    t1 = time.time()
    h.passModel(Lp)
    h.run()
    sol = h.getSolution()
    x = np.array(sol.col_value)
    mu = -np.array(sol.row_dual)
    print(f"3x{k}: {nall} words, {N} rows{' (orbits)' if sym else ''}, {nv} variables; "
          f"value {x[0]:.6f}, sum mu {mu.sum():.4f} (setup {t1 - t0:.0f}s, LP {time.time() - t1:.0f}s)",
          flush=True)
    mass = {}
    for j in range(k - 2):
        cc = code[words[:, j], words[:, j + 1], words[:, j + 2]]
        g = ~ok[cc]
        for cl, m in zip(canon[cc[g]], mu[g]):
            mass[cl] = mass.get(cl, 0) + m
    tot = sum(mass.values())
    items = sorted(mass.items(), key=lambda t: -t[1])
    for thr in (1e-3, 1e-4, 1e-5, 1e-6, 1e-8):
        S = [c for c, m in items if m > thr]
        print(f"  classes with mass > {thr:g}: {len(S)} ({len(set(S) - crystal)} outside crystals)")
    print("  top:", ", ".join(f"{c:#07x}{'*' if c in crystal else ''} {m / tot:.3f}" for c, m in items[:25]))
    json.dump([[int(c), float(m)] for c, m in items], open(f'logs/thin_support_3{k}.json', 'w'))


if __name__ == '__main__':
    main()

"""Close the allowed set under density-1/2 configurations of vertical period p.

The allowed windows should be exactly those that occur in some period-2 configuration of density
1/2.  For each p, take the cyclic 3 x p words whose windows are allowed or in the search set
(CLASS, default every glue class), solve max density over circulations by interior point (no
crossover: the solution is in the relative interior of the optimal face, so its support is the
union of all optimal cycles), and if the maximum is 1/2 add the classes of every window on those
cycles to the allowed set.  Repeat while it grows.  Writes logs/p2_allowed_closure.json (the
classes added, by p).
usage: [CLASS=0x..,..] python3 p2_vperiod_closure.py PMIN PMAX   (run from search/)"""
import json
import os
import sys
import time
import numpy as np
import scipy.sparse as sp
import highspy
from p2_family_core import tables
from p2_glue_vocab import canon_table
from p2_thin_colgen import row_codes, two
from p2_vperiod import cyclic_words


def optimal_support(w, p):
    """Support of an interior optimal circulation of max mean density; returns (value, support mask)."""
    N = len(w)
    val = 0.5 * (((w >> 1) & 1) + ((w >> 4) & 1)).sum(axis=1) / p
    Lk = np.zeros(N, dtype=np.int64); Rk = np.zeros(N, dtype=np.int64)
    for j in range(p):
        Lk |= two(w[:, j], 0) << (4 * j)
        Rk |= two(w[:, j], 1) << (4 * j)
    uk, inv = np.unique(np.r_[Lk, Rk], return_inverse=True)
    n = len(uk)
    e = np.arange(N)
    A = sp.csc_matrix((np.r_[-np.ones(N), np.ones(N), np.ones(N)],
                       (np.r_[inv[:N], inv[N:], np.full(N, n)], np.r_[e, e, e])), shape=(n + 1, N))
    A.sum_duplicates()
    A.eliminate_zeros()
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm")
    h.setOptionValue("run_crossover", "off")
    h.setOptionValue("ipm_optimality_tolerance", 1e-10)
    inf = highspy.kHighsInf
    Lp = highspy.HighsLp()
    Lp.num_col_, Lp.num_row_ = N, n + 1
    Lp.sense_ = highspy.ObjSense.kMaximize
    Lp.col_cost_, Lp.col_lower_, Lp.col_upper_ = val, np.zeros(N), np.full(N, inf)
    Lp.row_lower_ = np.r_[np.zeros(n), 1.0]
    Lp.row_upper_ = np.r_[np.zeros(n), 1.0]
    Lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    Lp.a_matrix_.start_, Lp.a_matrix_.index_ = A.indptr.astype(np.int32), A.indices.astype(np.int32)
    Lp.a_matrix_.value_ = A.data
    h.passModel(Lp)
    h.run()
    x = np.array(h.getSolution().col_value)
    return float(x @ val), x > 1e-7 * x.max()


def main():
    pmin, pmax = int(sys.argv[1]), int(sys.argv[2])
    W3, ok, adm = tables()
    canon = canon_table()
    code = row_codes()
    allowed = ok.copy()
    if os.environ.get('CLASS'):
        search = np.isin(canon, np.array(sorted(int(c, 16) for c in os.environ['CLASS'].split(','))))
    else:
        search = adm.copy()
    added = {}
    for p in range(pmin, pmax + 1):
        while True:
            t0 = time.time()
            good = adm[code] & (allowed[code] | search[code])
            w = cyclic_words(good, p)
            v, sup = optimal_support(w, p)
            ws = w[sup]
            cl = set()
            for j in range(p):
                cc = code[ws[:, (j - 1) % p], ws[:, j], ws[:, (j + 1) % p]]
                cl |= set(np.unique(canon[cc[~allowed[cc]]]).tolist())
            print(f"p = {p}: {len(w)} words, max density {v:.6f}, {int(sup.sum())} on optimal cycles; "
                  f"new allowed classes {sorted(hex(c) for c in cl)} ({time.time() - t0:.0f}s)", flush=True)
            if v > 0.5 + 1e-7:
                print("  DENSITY ABOVE 1/2", flush=True)
                break
            if not cl:
                break
            added.setdefault(p, []).extend(sorted(int(c) for c in cl))
            allowed |= np.isin(canon, np.array(sorted(cl))) & adm
        json.dump({str(k): v for k, v in added.items()}, open('logs/p2_allowed_closure.json', 'w'))
    tot = sorted({c for v in added.values() for c in v})
    print(f"closure: {len(tot)} classes added: {[hex(c) for c in tot]}", flush=True)


if __name__ == '__main__':
    main()

"""Column generation for the full 3 x k thin-window period-2 LP, by glue motif classes.

The full 3 x k LP (p2_motif_thin.py without the motif restriction) has 2.3e9 patterns at k = 7.
Start from a motif set M (glue classes up to the 16 symmetries), solve the LP restricted to the
words whose 3x3 windows are allowed or in M, and price every admissible 3 x k word against its
certificate (thin_price.c), closed words only (all four keys occur in the restricted LP: such a
word with positive reduced cost improves the LP if added).  Add the NADD glue classes with the
largest violation to M and repeat until no closed word violates.  The final value is a lower bound
for the full 3 x k LP that no single new word can raise; the classes added on the way are the
motifs the relaxation reaches for at this window.  (Pricing with h = 0 on new keys is useless:
violations of order |h|.)
Mode 'value': the largest density c.  Mode 'kappa' (needs value 1/2): the largest kappa with
density + kappa * phi <= 1/2, phi the glue frequency of the 3x3 window at the centre.
usage: K=7 START=all|core3|none|0x..,0x.. NADD=20 python3 p2_thin_colgen.py   (run from search/)"""
import json
import os
import subprocess
import sys
import time
import numpy as np
import scipy.sparse as sp
import highspy
from p2_family_core import tables
from p2_glue_vocab import canon_table

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.join(HERE, 'logs', 'thin_colgen')
CORE3 = {0x056e8, 0x05eec, 0x0ad13}


def row_codes():
    r = np.arange(64)
    R0, R1, R2 = np.meshgrid(r, r, r, indexing='ij')
    code = np.zeros(R0.shape, dtype=np.int64)
    for jj, Rj in enumerate((R0, R1, R2)):
        for t in (0, 1):
            for ii in range(3):
                code |= ((Rj >> (ii + 3 * t)) & 1) << (t * 9 + 3 * jj + ii)
    return code


def words_of(good, k):
    words = np.argwhere(good)
    nxt = [np.flatnonzero(good[a // 64, a % 64]) for a in range(4096)]
    for _ in range(k - 3):
        last = words[:, -2] * 64 + words[:, -1]
        cnt = np.array([len(nxt[a]) for a in last])
        add = np.concatenate([nxt[a] for a in last]) if len(last) else np.zeros(0, dtype=np.int64)
        words = np.column_stack([np.repeat(words, cnt, axis=0), add])
    return words


def two(r, o):
    return ((r >> o) & 1) | (((r >> (o + 1)) & 1) << 1) | (((r >> (3 + o)) & 1) << 2) | (((r >> (4 + o)) & 1) << 3)


def lp_keys(words):
    w = words.astype(np.int64)
    k = w.shape[1]
    L = np.zeros(len(w), dtype=np.int64); R = L.copy(); T = L.copy(); B = L.copy()
    for j in range(k):
        L |= two(w[:, j], 0) << (4 * j)
        R |= two(w[:, j], 1) << (4 * j)
        if j < k - 1:
            B |= w[:, j] << (6 * j)
        if j > 0:
            T |= w[:, j] << (6 * (j - 1))
    return L, R, T, B


def solve(words, glue3, mode):
    """Returns (objective, hH keys, hH values, hV keys, hV values)."""
    N, k = words.shape
    oj = k // 2
    val = 0.5 * (((words[:, oj] >> 1) & 1) + ((words[:, oj] >> 4) & 1)).astype(float)
    g = glue3[words[:, oj - 1], words[:, oj], words[:, oj + 1]].astype(float)
    L, R, T, B = lp_keys(words)
    uH, invH = np.unique(np.r_[L, R], return_inverse=True)
    uV, invV = np.unique(np.r_[T, B], return_inverse=True)
    nH, nV = len(uH), len(uV)
    nv = 1 + nH + nV
    r = np.arange(N)
    col0 = -np.ones(N) if mode == 'value' else g
    A = sp.csc_matrix((np.r_[col0, -np.ones(N), np.ones(N), np.ones(N), -np.ones(N)],
                       (np.r_[r, r, r, r, r],
                        np.r_[np.zeros(N, dtype=np.int64), 1 + invH[:N], 1 + invH[N:],
                              1 + nH + invV[:N], 1 + nH + invV[N:]])), shape=(N, nv))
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
    lo, hi = np.full(nv, -highspy.kHighsInf), np.full(nv, highspy.kHighsInf)
    if mode == 'value':
        lo[0], hi[0] = -inf, inf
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
    x = np.array(h.getSolution().col_value)
    return x[0], uH, x[1:1 + nH], uV, x[1 + nH:]


def dump(path, keys, vals):
    with open(path, 'wb') as f:
        np.array([len(keys)], dtype=np.uint64).tofile(f)
        keys.astype(np.uint64).tofile(f)
        vals.astype(np.float64).tofile(f)


def main():
    k = int(os.environ.get('K', '7'))
    nadd = int(os.environ.get('NADD', '20'))
    start = os.environ.get('START', 'all')
    threads = os.environ.get('THREADS', '10')
    tol = float(os.environ.get('TOL', '1e-6'))
    W3, ok, adm = tables()
    canon = canon_table()
    per = json.load(open('logs/p2_glue_vocab.json'))
    if start == 'all':
        M = set().union(*map(set, per.values()))
    elif start == 'core3':
        M = set(CORE3)
    elif start == 'none':
        M = set()
    else:
        M = {int(c, 16) for c in start.split(',')}
    crystal = set().union(*map(set, per.values()))
    code = row_codes()
    glue3 = adm[code] & ~ok[code]
    work = os.path.join(WORK, f'k{k}_{start if len(start) < 20 else "custom"}')
    os.makedirs(work, exist_ok=True)
    exe = os.path.join(HERE, 'thin_price')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(exe + '.c'):
        subprocess.run(['cc', '-O3', '-march=native', '-pthread', '-o', exe, exe + '.c'], check=True)
    it = 0
    while True:
        t0 = time.time()
        inM = np.zeros(1 << 18, dtype=np.uint8)
        inM[np.array(sorted(M), dtype=np.int64)] = 1 if M else 0
        good = adm[code] & (ok[code] | inM[canon[code]].astype(bool))
        words = words_of(good, k)
        v, uH, hH, uV, hV = solve(words, glue3, 'value')
        mode, obj = 'value', v
        if v <= 0.5 + 1e-7:
            mode = 'kappa'
            obj, uH, hH, uV, hV = solve(words, glue3, 'kappa')
        t1 = time.time()
        dump(os.path.join(work, 'hH.bin'), uH, hH)
        dump(os.path.join(work, 'hV.bin'), uV, hV)
        with open(os.path.join(work, 'params.txt'), 'w') as f:
            f.write(f"{k} {v if mode == 'value' else 0.5:.15g} {0.0 if mode == 'value' else obj:.15g} {tol}\n")
        with open(os.path.join(work, 'tables.bin'), 'wb') as f:
            adm.astype(np.uint8).tofile(f); ok.astype(np.uint8).tofile(f); inM.tofile(f)
            canon.astype(np.uint32).tofile(f)
        out = subprocess.run([exe, work, threads], check=True, capture_output=True, text=True).stdout.strip()
        mx = np.fromfile(os.path.join(work, 'price.bin'), dtype=np.float64, count=1 << 18)
        cnt = np.fromfile(os.path.join(work, 'price.bin'), dtype=np.uint64, offset=8 << 18)
        viol = np.flatnonzero(cnt)
        print(f"iter {it}: |M| = {len(M)} ({len(M - crystal)} outside crystals), {len(words)} words, "
              f"{mode} = {obj:.6f}{'' if mode == 'value' else f' (1/{1 / obj:.2f})' if obj > 1e-9 else ''} "
              f"(LP {t1 - t0:.0f}s); pricing: {out}; {len(viol)} classes violate ({time.time() - t1:.0f}s)",
              flush=True)
        if len(viol) == 0:
            print(f"no closed word violates: {mode} = {obj:.6f} is closed-word optimal at 3x{k}", flush=True)
            break
        top = viol[np.argsort(-mx[viol])][:nadd]
        print("  add " + ", ".join(f"{c:#07x}{'*' if c in crystal else ''} ({mx[c]:.2e}, {cnt[c]})" for c in top),
              flush=True)
        M |= set(int(c) for c in top)
        it += 1
        json.dump(sorted(M), open(os.path.join(work, 'M.json'), 'w'))


if __name__ == '__main__':
    main()

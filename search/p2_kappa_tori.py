"""Which twisted tori satisfy deficit >= (glue windows)/K for every period-2 orbit (closed allowed set)?

Window 3x3 (K = 50 by default) or 3x4 (K = 70).  Three sources, per class of tori up to the
symmetries of the window (8 grid symmetries for 3x3; the reflections x -> -x, y -> -y for 3x4):
- families and cylinders: an orbit on a torus whose lattice contains v is a periodic history of the
  v-invariant system, so the exact kappa* of that system bounds it.  KAPPA_STAR lists kappa* with the
  closed allowed set (p2_kappa_family_cert.py, p2_genuine_closure.py; 3x4: p2_genuine_closure.py 3 4,
  cylinders only); (1,0), (1,1) and the cylinders w <= 3 carry no glue.  A vector covers the
  lattices that contain it when its kappa* >= 1/K.  (A larger allowed set only raises kappa*.)
- logs/p2_glue_cluster_33_closed.log (3x3; largest glue count m at deficit <= d): decided if, exactly,
  m = 0 at d = 0 and m <= K d for every d with K d < 2N (beyond, d >= m/K holds since m <= 2N).
- logs/p2_glue_cluster_{COLS}{ROWS}_kappa{K1}*.log (KAPPA=K1 runs, TORI=; later runs with longer TLIM
  or d = 0 alone; a no at K1 <= K or a yes at K1 >= K holds for K): decided if every needed d is answered no; a
  yes is a counterexample.
- d = 0 for N <= 32 by construction: the allowed sets contain every window of every density-1/2
  orbit on tori with at most 32 cells (torus/phases_*.log; the one garbled line there merges a
  still life, whose windows are static, with a period-2 orbit on <(4,0),(2,8)> whose 3x3 and 3x4
  windows are all in the sets).
Every lattice <(a,0),(s,b)> with N = ab <= NMAX cells is classified.  Prints the classes still
open per N, and writes them as TORI= for p2_glue_cluster.py to logs/p2_kappa_tori_open[_COLSROWS_K].txt.
usage: python3 p2_kappa_tori.py [COLS ROWS [K]] [NMAX]      (default 3 3 50 40; run from search/)"""
import glob
import re
import sys
from collections import defaultdict
from fractions import Fraction as F

INF = F(10 ** 9)
# kappa* of the systems computed exactly, per window: primitive family vectors (a, b) (all their
# images under the grid symmetries), and cylinders: ('h', w) = invariant under (w, 0), ('v', w) =
# invariant under (0, w)
KAPPA_STAR = {
    (3, 3): {(1, 0): INF, (1, 1): INF, (2, 1): F(1, 14), (3, 1): F(1, 50), (3, 2): F(1, 26),
             (4, 1): F(1, 48), (5, 1): F(1, 42), (5, 2): F(1, 56), (4, 3): F(1, 42), (6, 1): F(1, 26),
             **{(o, w): k for w, k in ((2, INF), (3, INF), (4, F(1, 24)), (5, F(1, 44)), (6, F(1, 42)))
                for o in 'hv'}},
    (3, 4): {**{('h', w): k for w, k in ((1, INF), (2, INF), (3, INF), (4, F(1, 28)), (5, F(1, 60)),
                                         (6, F(1, 44)))},
             **{('v', w): k for w, k in ((1, INF), (2, INF), (3, INF), (4, F(1, 24)), (5, F(1, 70)),
                                         (6, F(1, 48)))}},
}


def cover_set(cols, rows, K):
    S = set()
    for key, k in KAPPA_STAR[(cols, rows)].items():
        if k < F(1, K):
            continue
        if key[0] in ('h', 'v'):
            o, w = key
            S |= {(w, 0), (-w, 0)} if o == 'h' else {(0, w), (0, -w)}
        else:
            a, b = key
            S |= {(sx * x, sy * y) for x, y in ((a, b), (b, a)) for sx in (1, -1) for sy in (1, -1)}
    return S


def covered(S, a, b, s):
    """A vector of S in the lattice <(a,0),(s,b)>, or None."""
    return next(((x, y) for x, y in S if y % b == 0 and (x - (y // b) * s) % a == 0), None)


def hnf(v1, v2):
    """The lattice spanned by v1, v2 as (a, b, s): <(a,0),(s,b)>, 0 <= s < a."""
    N = abs(v1[0] * v2[1] - v1[1] * v2[0])
    (x1, y1), (x2, y2) = v1, v2
    while y2:
        q = y1 // y2
        x1, y1, x2, y2 = x2, y2, x1 - q * x2, y1 - q * y2
    if y1 < 0:
        x1, y1 = -x1, -y1
    return N // y1, y1, x1 % (N // y1)


def canon(a, b, s, transpose=True):
    out = []
    for tr in ((0, 1) if transpose else (0,)):
        for sx in (1, -1):
            for sy in (1, -1):
                f = lambda v: ((v[1] if tr else v[0]) * sx, (v[0] if tr else v[1]) * sy)
                out.append(hnf(f((a, 0)), f((s, b))))
    return min(out)


def read(path):
    res = {}
    for line in open(path):
        m = re.match(r'\s+N=(\d+) <\((\d+),0\),\((\d+),(\d+)\)>: (.*) \(\d+s\)', line)
        if m:
            N, a, s, b = map(int, m.groups()[:4])
            res[(a, b, s)] = m[5].split()
    return res


def main():
    args = [int(v) for v in sys.argv[1:]]
    cols, rows = args[:2] if len(args) >= 2 else (3, 3)
    K = args[2] if len(args) >= 4 else (50 if (cols, rows) == (3, 3) else 70)
    NMAX = args[-1] if len(args) in (1, 3, 4) else 40
    square = cols == rows
    S = cover_set(cols, rows, K)
    clus = read('logs/p2_glue_cluster_33_closed.log') if square else {}
    kap = {}                              # per torus, per d: a decided answer wins over '?'
    for f in sorted(glob.glob(f'logs/p2_glue_cluster_{cols}{rows}_kappa*.log')):
        K1 = int(re.search(r'_kappa(\d+)', f)[1])   # no at K1 <= K and yes at K1 >= K carry over to K
        for L, v in read(f).items():
            for x in v:
                d, r = x.split(':')
                if kap.setdefault(L, {}).get(d, '?') == '?' and ((r == 'no' and K1 <= K) or (r == 'yes' and K1 >= K)):
                    kap[L][d] = r
    classes = defaultdict(lambda: defaultdict(list))
    for N in range(1, NMAX + 1):
        for a in range(1, N + 1):
            if N % a == 0:
                for s in range(a):
                    classes[N][canon(a, N // a, s, square)].append((a, N // a, s))
    still, bad = [], []
    print(f"{cols}x{rows}, K = {K}: covering vectors {sorted(v for v in S if v[0] >= 0 and v[1] >= 0)}",
          flush=True)
    for N in sorted(classes):
        need = [d for d in range(N) if K * d < 2 * N]          # d >= m/K is automatic beyond (m <= 2N)
        def ok_clus(v):
            return (len(v) > need[-1] and v[0] == '0'
                    and all(not v[d].endswith('+') and int(v[d]) <= K * d for d in need[1:]))
        ok_kap = lambda r: all(r.get(f"d={d}") == 'no' or (d == 0 and N <= 32) for d in need)
        n_cov = n_sat = n_kap = 0
        op = []
        for c, lats in sorted(classes[N].items()):
            if any(kap.get(L, {}).get(f"d={d}") == 'yes' for L in lats for d in need):
                bad.append(c)
            if covered(S, *c):
                n_cov += 1
            elif any(ok_clus(clus[L]) for L in lats if L in clus):
                n_sat += 1
            elif any(ok_kap(kap.get(L, {})) for L in lats):
                n_kap += 1
            else:
                op.append(c)
        still += op
        print(f"N={N}: {len(classes[N])} classes; covered by a family or cylinder {n_cov}, decided by the "
              f"cluster run {n_sat}, by KAPPA={K} or construction {n_kap}; open {len(op)} {op if op else ''}", flush=True)
    print(f"open classes: {len(still)}; counterexamples: {bad if bad else 'none'}", flush=True)
    suffix = '' if (cols, rows, K) == (3, 3, 50) else f'_{cols}{rows}_{K}'
    with open(f'logs/p2_kappa_tori_open{suffix}.txt', 'w') as f:
        f.write(';'.join(f"{a},{b},{s}" for a, b, s in still) + '\n')


if __name__ == '__main__':
    main()

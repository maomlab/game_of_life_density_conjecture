"""Which twisted tori satisfy deficit >= (glue windows)/50 for every period-2 orbit (3x3, closed allowed set)?

Three sources, per class of tori up to the 8 grid symmetries:
- families and cylinders: an orbit on a torus whose lattice contains v is a periodic history of the
  v-invariant system, so the exact kappa* of that system bounds it.  kappa* >= 1/50 for the primitive
  vectors (2,1), (3,1), (3,2), (4,1), (5,1) (p2_genuine_closure.py) and the cylinders w = 4, 5, 6
  (p2_kappa_glue.py); (1,0), (1,1) and w = 2, 3 carry no glue on any cycle.  So every lattice that
  contains a primitive vector with |a| + |b| <= 6 or a vector (w, 0), (0, w) with w <= 6 is covered.
- logs/p2_glue_cluster_33_closed.log (largest glue count m at deficit <= d): decided if, exactly,
  m = 0 at d = 0 and m <= 50 d for every d with 50 d < 2N (beyond, d >= m/50 holds since m <= 2N;
  for N <= 50 only d = 0, 1 matter).
- logs/p2_glue_cluster_33_kappa50*.log (KAPPA=50 runs on the remaining classes, TORI=; later runs
  with longer TLIM or d = 0 alone): decided if every needed d is answered no (a decided answer in
  any run counts); a yes is a counterexample.
Every lattice <(a,0),(s,b)> with N = ab <= NMAX cells is classified.  Prints the classes still
open per N, and writes them as TORI= for p2_glue_cluster.py to logs/p2_kappa_tori_open.txt.
usage: python3 p2_kappa_tori.py [NMAX]      (default 40; run from search/)"""
import glob
import os
import re
import sys
from collections import defaultdict

COVER = [(1, 0), (1, 1), (2, 1), (3, 1), (3, 2), (4, 1), (5, 1)] + [(w, 0) for w in range(2, 7)]
S = {(sx * x, sy * y) for a, b in COVER for x, y in ((a, b), (b, a)) for sx in (1, -1) for sy in (1, -1)}


def covered(a, b, s):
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


def canon(a, b, s):
    out = []
    for tr in (0, 1):
        for sx in (1, -1):
            for sy in (1, -1):
                f = lambda v: ((v[1] if tr else v[0]) * sx, (v[0] if tr else v[1]) * sy)
                out.append(hnf(f((a, 0)), f((s, b))))
    return min(out)


def read(path):
    res = {}
    if os.path.exists(path):
        for line in open(path):
            m = re.match(r'\s+N=(\d+) <\((\d+),0\),\((\d+),(\d+)\)>: (.*) \(\d+s\)', line)
            if m:
                N, a, s, b = map(int, m.groups()[:4])
                res[(a, b, s)] = m[5].split()
    return res


def main():
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    clus = read('logs/p2_glue_cluster_33_closed.log')
    kap = defaultdict(dict)               # per torus, per d: a decided answer wins over '?'
    for f in sorted(glob.glob('logs/p2_glue_cluster_33_kappa50*.log')):
        for L, v in read(f).items():
            for x in v:
                d, r = x.split(':')
                if kap[L].get(d, '?') == '?':
                    kap[L][d] = r
    classes = defaultdict(lambda: defaultdict(list))
    for N in range(1, NMAX + 1):
        for a in range(1, N + 1):
            if N % a == 0:
                for s in range(a):
                    classes[N][canon(a, N // a, s)].append((a, N // a, s))
    still, bad = [], []
    for N in sorted(classes):
        need = [d for d in range(N) if 50 * d < 2 * N]        # d >= m/50 is automatic beyond (m <= 2N)
        def ok_clus(v):
            return (len(v) > need[-1] and v[0] == '0'
                    and all(not v[d].endswith('+') and int(v[d]) <= 50 * d for d in need[1:]))
        ok_kap = lambda r: all(r.get(f"d={d}") == 'no' for d in need)
        n_cov = n_sat = n_kap = 0
        op = []
        for c, lats in sorted(classes[N].items()):
            if any(kap[L].get(f"d={d}") == 'yes' for L in lats if L in kap for d in need):
                bad.append(c)
            if covered(*c):
                n_cov += 1
            elif any(ok_clus(clus[L]) for L in lats if L in clus):
                n_sat += 1
            elif any(ok_kap(kap[L]) for L in lats if L in kap):
                n_kap += 1
            else:
                op.append(c)
        still += op
        print(f"N={N}: {len(classes[N])} classes; covered by a family or cylinder {n_cov}, decided by the "
              f"cluster run {n_sat}, by KAPPA=50 {n_kap}; open {len(op)} {op if op else ''}", flush=True)
    print(f"open classes: {len(still)}; counterexamples: {bad if bad else 'none'}", flush=True)
    with open('logs/p2_kappa_tori_open.txt', 'w') as f:
        f.write(';'.join(f"{a},{b},{s}" for a, b, s in still) + '\n')


if __name__ == '__main__':
    main()

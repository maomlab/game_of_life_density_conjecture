"""Which twisted tori satisfy deficit >= (glue windows)/50 for every period-2 orbit (3x3, closed allowed set)?

Three sources, per class of tori up to the 8 grid symmetries:
- families and cylinders: an orbit on a torus whose lattice contains v is a periodic history of the
  v-invariant system, so the exact kappa* of that system bounds it.  kappa* >= 1/50 for the primitive
  vectors (2,1), (3,1), (3,2), (4,1), (5,1) (p2_genuine_closure.py) and the cylinders w = 4, 5, 6
  (p2_kappa_glue.py); (1,0), (1,1) and w = 2, 3 carry no glue on any cycle.  So every lattice that
  contains a primitive vector with |a| + |b| <= 6 or a vector (w, 0), (0, w) with w <= 6 is covered.
- logs/p2_glue_cluster_33_closed.log (largest glue count m at deficit <= d): decided if m = 0 at
  d = 0 and m <= 50 at d = 1, both exact (for N <= 50, d >= 2 forces d >= m/50 since m <= 2N).
- logs/p2_glue_cluster_33_kappa50.log (KAPPA=50 on the remaining classes, TLIM=600) and
  logs/p2_glue_cluster_33_kappa50_long.log (on those still open, TLIM=2400) and
  logs/p2_glue_cluster_33_kappa50_d0.log (d = 0 only, TLIM=14400): decided if every answer is no
  (a later d = 0 answer completes an earlier d = 1 one); a yes is a counterexample.
Prints the classes still open per N, and writes them as TORI= for p2_glue_cluster.py to
logs/p2_kappa_tori_open.txt.
usage: python3 p2_kappa_tori.py      (run from search/)"""
import os
import re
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
    clus = read('logs/p2_glue_cluster_33_closed.log')
    kap = read('logs/p2_glue_cluster_33_kappa50.log')
    for f in ('logs/p2_glue_cluster_33_kappa50_long.log', 'logs/p2_glue_cluster_33_kappa50_d0.log'):
        for L, v in read(f).items():
            kap[L] = [x for x in kap.get(L, []) if x.split(':')[0] not in {y.split(':')[0] for y in v}] + v
    classes = defaultdict(lambda: defaultdict(list))
    for L, v in clus.items():
        classes[L[0] * L[1]][canon(*L)].append(v)
    ok_clus = lambda v: v[0] == '0' and not v[1].endswith('+') and int(v[1]) <= 50
    ok_kap = lambda v: all(x.endswith(':no') for x in v)
    still, bad = [], []
    for N in sorted(classes):
        n_cov = n_sat = n_kap = 0
        op = []
        for c, vals in sorted(classes[N].items()):
            if any('yes' in x for L, v in kap.items() if canon(*L) == c for x in v):
                bad.append(c)
            if covered(*c):
                n_cov += 1
            elif any(ok_clus(v) for v in vals):
                n_sat += 1
            elif any(ok_kap(v) for L, v in kap.items() if canon(*L) == c):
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

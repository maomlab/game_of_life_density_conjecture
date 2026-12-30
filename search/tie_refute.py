"""A mixture of real patterns that refutes a family of ties, checked in rational numbers (2026-12-29, ROADMAP G.8).

search/tie_real.py finds weights in floating point.  Here, with a Life rule and statistics of its own (no numpy): for patterns p on tori, c_p = mean of x + F(x) - 1, d_p = the frequencies of the
features of (x, F(x)) minus those of (F(x), F(F(x))).  If w_p >= 0, sum w_p = 1 and sum w_p d_p = 0, then for EVERY Theta of the family some p has mean of e >= sum w_p c_p.  The weights are solved for
exactly from the supporting patterns.

usage: tie_refute.py TIE DIR OUT.json   from DIR/lib.npz, DIR/dual.npz        tie_refute.py cut DIR/refuted.json OUT.json   from search/tie_cut.py        tie_refute.py check OUT.json   (python3 alone)"""
import json
import sys
from collections import Counter
from fractions import Fraction as Q


def life(x):
    R, C = len(x), len(x[0])
    n = [[sum(x[(r + i) % R][(c + j) % C] for i in (-1, 0, 1) for j in (-1, 0, 1)) - x[r][c] for c in range(C)] for r in range(R)]
    return [[int(n[r][c] == 3 or (x[r][c] == 1 and n[r][c] == 2)) for c in range(C)] for r in range(R)]


def features(x, y, tie):
    R, C = len(x), len(x[0])
    ring = lambda z, r, c: sum(z[(r + i) % R][(c + j) % C] for i in (-1, 0, 1) for j in (-1, 0, 1)) - z[r][c]     # noqa: E731
    f = {'cells': lambda r, c: (x[r][c], y[r][c]), 'x': lambda r, c: (x[r][c], ring(x, r, c)), 'sums': lambda r, c: (x[r][c] + ring(x, r, c), y[r][c] + ring(y, r, c)),
         'counts': lambda r, c: (x[r][c], y[r][c], ring(x, r, c), ring(y, r, c))}[tie]
    return Counter(f(r, c) for r in range(R) for c in range(C))


def row(x, tie):
    y, N = life(x), len(x) * len(x[0])
    a, b = features(x, y, tie), features(y, life(y), tie)
    return Q(sum(map(sum, x)) + sum(map(sum, y)) - N, N), {k: Q(a[k] - b[k], N) for k in a.keys() | b.keys() if a[k] != b[k]}


def weights(rows):
    """the solution of sum w d = 0, sum w = 1, if it is the only one"""
    keys, n = sorted({k for _, d in rows for k in d}), len(rows)
    A = [[d.get(k, Q(0)) for _, d in rows] + [Q(0)] for k in keys] + [[Q(1)] * n + [Q(1)]]
    at = 0
    for j in range(n):
        i = next((i for i in range(at, len(A)) if A[i][j]), None)
        if i is None:
            raise SystemExit('the weights are not unique')
        A[at], A[i] = A[i], A[at]
        A[at] = [v / A[at][j] for v in A[at]]
        for i in range(len(A)):
            if i != at and A[i][j]:
                f = A[i][j]
                A[i] = [u - f * v for u, v in zip(A[i], A[at])]
        at += 1
    assert not any(r[-1] for r in A[at:]), 'no solution'
    return [A[i][-1] for i in range(n)]


def check(J):
    pats = [[[int(ch) for ch in r] for r in p['x']] for p in J['patterns']]
    rows, w = [row(x, J['tie']) for x in pats], [Q(p['w']) for p in J['patterns']]
    total = Counter()
    for v, (_, d) in zip(w, rows):
        for k, q in d.items():
            total[k] += v * q
    assert all(v >= 0 for v in w) and sum(w) == 1 and not any(total.values()), 'not a mixture with balanced features'
    v = sum(a * c for a, (c, _) in zip(w, rows))
    assert v == Q(J['value']) and v > 0
    print(f"HOLDS: family '{J['tie']}': {len(w)} patterns, mean of e at least {v} = {float(v):.7f} for every tie of the family")


def main():
    if sys.argv[1] == 'check':
        return [check(json.load(open(f))) for f in sys.argv[2:]]
    if sys.argv[1] == 'cut':                                  # search/tie_cut.py: patterns 'R C shift bits' on tori that close with a shift, written out on plain ones
        tie, pats = 'x', []
        for q in json.load(open(sys.argv[2]))['src']:
            R, C, sh, bits = q.split()
            R, C, sh = int(R), int(C), int(sh)
            n = next(k for k in range(1, C + 1) if k * sh % C == 0)
            pats.append([[int(bits[r % R * C + (c + sh * (r // R)) % C]) for c in range(C)] for r in range(n * R)])
        return finish(tie, pats, sys.argv[3])
    import numpy as np
    tie, D, out = sys.argv[1:4]
    Z, w = np.load(f'{D}/lib.npz'), np.load(f'{D}/dual.npz')['w']
    X = []
    for f in Z.files:
        R, C = map(int, f.split('_'))
        X += [(R, C, b) for b in Z[f]]
    assert len(X) == len(w)
    pats = [np.unpackbits(X[i][2], count=X[i][0] * X[i][1]).reshape(X[i][0], X[i][1]).tolist() for i in np.flatnonzero(w > 1e-9)]
    finish(tie, pats, out)


def finish(tie, pats, out):
    rows = [row(x, tie) for x in pats]
    q = weights(rows)
    v = sum(a * c for a, (c, _) in zip(q, rows))
    J = dict(tie=tie, value=str(v), patterns=[dict(w=str(a), x=[''.join(map(str, r)) for r in x]) for a, x in zip(q, pats)])
    check(J)
    json.dump(J, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()

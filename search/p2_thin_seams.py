"""How long does an extreme thin pseudo-measure survive?  (Fake seams between periodic strips.)

An optimal vertex of a restricted 3 x k thin LP (p2_thin_vertex.py) is a circulation of words; it
splits into vertical cycles, i.e. periodic 3-column strips with weights.  Two strips fit side by
side when the right two columns of one equal the left two columns of the other as periodic
sequences; chains of fitting strips are genuine patches.  The measure stays feasible for the
3 x K LP, for every K, exactly as long as the weighted multisets of left and right 2-column
K-row windows agree.  This finds the first K where they differ: below it the full thin LP has
value at least the measure's density.
usage: python3 p2_thin_seams.py logs/thin_vertex_3K_TAG.json [KMAX]   (run from search/)"""
import json
import sys
from collections import Counter
from fractions import Fraction


def two(r, o):
    return ((r >> o) & 1) | (((r >> (o + 1)) & 1) << 1) | (((r >> (3 + o)) & 1) << 2) | (((r >> (4 + o)) & 1) << 3)


def cycles_of(W, mass):
    """Decompose the circulation (integer masses) into weighted cycles of words."""
    top = {}
    for n, w in enumerate(W):
        top.setdefault(w[:-1], []).append(n)
    m = list(mass)
    out = []
    while any(m):
        s = next(n for n in range(len(W)) if m[n])
        path, pos, n = [], {}, s
        while n not in pos:
            pos[n] = len(path)
            path.append(n)
            n = next(x for x in top[W[n][1:]] if m[x])
        cyc = path[pos[n]:]
        wgt = min(m[x] for x in cyc)
        for x in cyc:
            m[x] -= wgt
        out.append((cyc, wgt))
    return out


def main():
    d = json.load(open(sys.argv[1]))
    kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    W = [tuple(w) for w in d['words']]
    q = min(d['mass'])
    unit = Fraction(q).limit_denominator(100000)
    mass = [round(x / float(unit)) for x in d['mass']]
    cyc = cycles_of(W, mass)
    strips = []
    for c, wgt in cyc:
        rows = [W[n][0] for n in c]
        dens = Fraction(sum(((r >> 1) & 1) + ((r >> 4) & 1) for r in rows), 2 * len(rows))
        strips.append((rows, wgt, dens))
    tot = sum(len(r) * w for r, w, _ in strips)
    dens = sum(len(r) * w * dn for r, w, dn in strips) / tot
    print(f"{len(W)} words, {len(strips)} strips, periods {sorted(len(r) for r, _, _ in strips)}, "
          f"weights {sorted({w for _, w, _ in strips})}; density {dens} = {float(dens):.6f}")

    def cyc_canon(seq):
        return min(tuple(seq[i:] + seq[:i]) for i in range(len(seq)))
    left = [cyc_canon([two(r, 0) for r in rows]) for rows, _, _ in strips]
    right = [cyc_canon([two(r, 1) for r in rows]) for rows, _, _ in strips]
    fits = [(i, j) for i in range(len(strips)) for j in range(len(strips)) if right[i] == left[j]]
    print(f"strip pairs that fit exactly side by side: {len(fits)}")
    for K in range(1, kmax + 1):
        cnt = Counter()
        for rows, w, _ in strips:
            n = len(rows)
            for o, sgn in ((0, 1), (1, -1)):
                s = [two(r, o) for r in rows]
                for i in range(n):
                    cnt[tuple(s[(i + t) % n] for t in range(K))] += sgn * w
        bad = {key: v for key, v in cnt.items() if v}
        if bad:
            print(f"left and right 2-column windows first differ at K = {K} rows "
                  f"({len(bad)} windows unbalanced): the measure is feasible for K <= {K - 1}")
            return
    print(f"left and right windows agree up to K = {kmax}")


if __name__ == '__main__':
    main()

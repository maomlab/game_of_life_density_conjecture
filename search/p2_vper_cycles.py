"""The density-1/2 cycles of the vertical-period-p family (vper_tight.c, DIR/cyc_words.bin).

Groups the words on density-1/2 cycles into strongly connected components of the graph
L -> R, reports for each component its size, whether it carries glue (windows outside the
allowed set), and draws one shortest glue-carrying cycle per component class (up to vertical
rotation) as a torus of p rows (phase 0 | phase 1), checked by direct simulation.
usage: python3 p2_vper_cycles.py P DIR   (run from search/)"""
import sys
from collections import defaultdict, deque
import numpy as np
from p2_family_core import tables
from p2_glue_vocab import canon_table
from p2_thin_colgen import row_codes, two


def life(X):
    n = sum(np.roll(np.roll(X, a, 0), b, 1) for a in (-1, 0, 1) for b in (-1, 0, 1)) - X
    return ((n == 3) | ((X == 1) & (n == 2))).astype(np.uint8)


def main():
    p, d = int(sys.argv[1]), sys.argv[2]
    W3, ok, adm = tables(); canon = canon_table(); code = row_codes()
    w = np.fromfile(f'{d}/cyc_words.bin', dtype=np.uint8).reshape(-1, p).astype(np.int64)
    L = [sum(int(two(r, 0)) << (4 * j) for j, r in enumerate(row)) for row in w]
    R = [sum(int(two(r, 1)) << (4 * j) for j, r in enumerate(row)) for row in w]
    gl = [[int(canon[code[row[(j - 1) % p], row[j], row[(j + 1) % p]]]) for j in range(p)
           if not ok[code[row[(j - 1) % p], row[j], row[(j + 1) % p]]]] for row in w]
    # components by union-find on L, R
    par = {}
    def f(x):
        while par.setdefault(x, x) != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for a, b in zip(L, R):
        par[f(a)] = f(b)
    comp = defaultdict(list)
    for e, a in enumerate(L):
        comp[f(a)].append(e)
    print(f"vertical period {p}: {len(w)} words on density-1/2 cycles, {len(comp)} components")
    out = defaultdict(list)
    for e in range(len(w)):
        out[L[e]].append(e)
    shown = 0
    stats = []
    for root, es in sorted(comp.items(), key=lambda t: -len(t[1])):
        g = sorted({c for e in es for c in gl[e]})
        stats.append((len(es), len(g)))
        if not g or shown >= 6:
            continue
        # shortest cycle through a glue edge: BFS from R(e0) back to L(e0)
        e0 = next(e for e in es if gl[e])
        prev = {R[e0]: None}; q = deque([R[e0]]); found = None
        while q and found is None:
            u = q.popleft()
            for e in out[u]:
                v = R[e]
                if v not in prev:
                    prev[v] = (u, e); q.append(v)
                if v == L[e0] and found is None:
                    found = e
        path = [e0]
        v = L[e0]
        back = []
        while v != R[e0]:
            u, e = prev[v]; back.append(e); v = u
        path += list(reversed(back))
        X = np.array([[(w[e][j] >> 1) & 1 for e in path] for j in range(p)], dtype=np.uint8)
        Y = np.array([[(w[e][j] >> 4) & 1 for e in path] for j in range(p)], dtype=np.uint8)
        okF, okB = np.array_equal(life(X), Y), np.array_equal(life(Y), X)
        ng = sum(len(gl[e]) for e in path)
        print(f"component of {len(es)} words, glue classes {[hex(c) for c in g]}")
        print(f"  shortest glue cycle: {len(path)} columns, Life {okF and okB}, density "
              f"{(X.sum() + Y.sum())}/{2 * p * len(path)}, glue windows {ng} of {p * len(path)}")
        for j in reversed(range(p)):
            print('    ' + ''.join('#' if v else '.' for v in X[j]) + '   ' + ''.join('#' if v else '.' for v in Y[j]))
        shown += 1
    print("components (words, glue classes):", stats)


if __name__ == '__main__':
    main()

"""The smallest dangerous motif sets: glue classes that, with the allowed windows alone, already let
the window LP exceed density 1/2.

Start from the glue classes of the given families (logs/p2_glue_vocab.json) and drop classes one at
a time as long as the restricted LP (p2_motif_lp.py) stays above 1/2; the result is an irreducible
dangerous set (removing any one class brings the value back to 1/2).  Printed: the classes (18-bit
canonical codes of the pair window) and which crystals use them.
usage: [ROWS=4] python3 p2_motif_core.py FAMILY [FAMILY ...]   (run from search/)"""
import json
import os
import sys
import numpy as np
from p2avg_lp import setup
from certlib import admissible_patterns
from p2_family_core import PAIR, CACHE
from p2_glue_vocab import canon_table
from p2_motif_lp import build, solve


def main():
    rows = int(os.environ.get('ROWS', '3'))
    W, cons, terms = setup(3, rows)
    pats = admissible_patterns(W, cons)
    ok = np.zeros(1 << 18, dtype=bool)
    ok[np.load(CACHE)] = True
    canon = canon_table()
    per = json.load(open('logs/p2_glue_vocab.json'))
    idx = {tuple(q): k for k, q in enumerate(W)}
    subs = []
    for c in ([0] if rows == 3 else [-1, 0]):
        sub = np.zeros(len(pats), dtype=np.int64)
        for n, (i, j, t) in enumerate(PAIR):
            sub |= ((pats >> idx[(i, j + c, t)]) & 1) << n
        subs.append(canon[sub] * np.where(ok[sub], 0, 1) - np.where(ok[sub], 1, 0))  # -1: allowed

    def value(classes):
        arr = np.array(sorted(classes))
        keep = np.ones(len(pats), dtype=bool)
        for cl in subs:
            keep &= (cl < 0) | np.isin(cl, arr)
        A, val, nv = build(W, cons, terms, pats[keep])
        return solve(A, val, nv)

    M = set()
    for f in sys.argv[1:]:
        M |= set(per[f])
    v = value(M)
    print(f"3x{rows}: {len(M)} classes of {', '.join(sys.argv[1:])}: value {v:.6f}", flush=True)
    if v <= 0.5 + 1e-7:
        return
    for c in sorted(M):
        if len(M) > 1 and value(M - {c}) > 0.5 + 1e-7:
            M.discard(c)
    v = value(M)
    users = {c: [f for f, cl in per.items() if c in cl] for c in M}
    print(f"irreducible dangerous set: {len(M)} classes, value {v:.6f}", flush=True)
    for c in sorted(M):
        print(f"  class {c:#07x}: in the crystals of {', '.join(users[c])}", flush=True)


if __name__ == '__main__':
    main()

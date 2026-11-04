"""Irreducible dangerous motif set on the 3 x k thin window.

Start from a motif set (CLASS) whose restricted thin LP has value > 1/2 and drop classes one at a
time as long as the value stays > 1/2; print the remaining classes, the crystals that use them,
and the value.  Free potentials, interior point (p2_thin_colgen.solve).
usage: K=7 CLASS=0x..,0x.. python3 p2_thin_core.py   (run from search/)"""
import json
import os
import numpy as np
from p2_family_core import tables
from p2_glue_vocab import canon_table
from p2_thin_colgen import row_codes, words_of, solve


def main():
    k = int(os.environ.get('K', '7'))
    M = [int(c, 16) for c in os.environ['CLASS'].split(',')]
    W3, ok, adm = tables()
    canon = canon_table()
    code = row_codes()
    glue3 = adm[code] & ~ok[code]
    per = json.load(open('logs/p2_glue_vocab.json'))

    def value(S):
        good = adm[code] & (ok[code] | np.isin(canon[code], np.array(sorted(S))))
        return solve(words_of(good, k), glue3, 'value')[0]

    v = value(M)
    print(f"3x{k}: {len(M)} classes, value {v:.6f}", flush=True)
    if v <= 0.5 + 1e-7:
        return
    for c in sorted(M, key=lambda c: -c):
        rest = [x for x in M if x != c]
        w = value(rest)
        if w > 0.5 + 1e-7:
            M = rest
            print(f"  drop {c:#07x}: {w:.6f}", flush=True)
        else:
            print(f"  keep {c:#07x} (without it {w:.6f})", flush=True)
    v = value(M)
    print(f"irreducible dangerous set at 3x{k}: {len(M)} classes, value {v:.6f}", flush=True)
    for c in sorted(M):
        print(f"  {c:#07x}: {', '.join(f for f, cl in per.items() if c in cl) or 'no crystal'}", flush=True)


if __name__ == '__main__':
    main()

"""Thin-window LPs (3 x k pair windows) restricted to the allowed windows plus a few glue motifs.

A 3 x k pattern is a word of k rows (3 cells x 2 phases each) in which every three consecutive
rows form an admissible 3x3 pair window that is allowed or in the motif set M (on a 3-column
window this is exactly admissibility: every partial constraint lies inside a 3x3 sub-window).
With few motifs these words are few, so k can go far beyond the full LP (3 x 8).  For each k:
the LP value (largest density of a pseudo-measure on these windows, transfers of p2avg_lp.setup),
and when it is 1/2 the largest kappa with density + kappa * phi <= 1/2.
usage: [KMIN=k] CLASS=0x..,0x.. | MOTIFS=a,b:c,d | MOTIFS=all  python3 p2_motif_thin.py KMAX
       (run from search/)"""
import json
import os
import sys
import numpy as np
from p2avg_lp import setup
from p2_family_core import tables
from p2_glue_vocab import canon_table
from p2_motif_lp35 import lp


def main():
    KMAX = int(sys.argv[1])
    W3, ok, adm = tables()
    canon = canon_table()
    if os.environ.get('CLASS'):
        M = {int(c, 16) for c in os.environ['CLASS'].split(',')}
    else:
        per = json.load(open('logs/p2_glue_vocab.json'))
        M = set()
        fams = per if os.environ['MOTIFS'] == 'all' else os.environ['MOTIFS'].split(':')
        for f in fams:
            M |= set(per[f])
    Marr = np.array(sorted(M))
    r = np.arange(64)
    R0, R1, R2 = np.meshgrid(r, r, r, indexing='ij')
    code = np.zeros(R0.shape, dtype=np.int64)
    for jj, Rj in enumerate((R0, R1, R2)):
        for t in (0, 1):
            for ii in range(3):
                code |= ((Rj >> (ii + 3 * t)) & 1) << (t * 9 + 3 * jj + ii)
    good = adm[code] & (ok[code] | np.isin(canon[code], Marr))
    glue3 = ~ok[code]
    words = np.argwhere(good)                       # k = 3: rows (r0, r1, r2)
    print(f"motifs {sorted(hex(c) for c in M)}: {int(good.sum())} 3x3 windows", flush=True)
    for k in range(3, KMAX + 1):
        if k > 3:                                   # extend by one row on top
            last = words[:, -2] * 64 + words[:, -1]
            nxt = [np.flatnonzero(good[a // 64, a % 64]) for a in range(4096)]
            cnt = np.array([len(nxt[a]) for a in last])
            base = np.repeat(words, cnt, axis=0)
            add = np.concatenate([nxt[a] for a in last]) if len(last) else np.zeros(0, dtype=np.int64)
            words = np.column_stack([base, add])
        W, cons, terms = setup(3, k)
        oj = k // 2
        P = np.zeros(len(words), dtype=np.int64)
        for j in range(k):
            for t in (0, 1):
                for i in range(3):
                    P |= ((words[:, j] >> (i + 3 * t)) & 1) << (t * 3 * k + 3 * j + i)
        assert W[1] == (0, -oj, 0) and W[3 * k] == (-1, -oj, 1)
        # glue of the 3x3 window centred at the origin (rows oj-1, oj, oj+1)
        g0 = glue3[words[:, oj - 1], words[:, oj], words[:, min(oj + 1, k - 1)]].astype(float)
        if k < int(os.environ.get('KMIN', '3')):
            continue
        print(f"3x{k}: {len(P)} patterns", flush=True)
        lp(W, terms, P, g0)


if __name__ == '__main__':
    main()

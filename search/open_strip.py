"""Exact open strips and the Myhill-Nerode diagnostic (ROADMAP 0.1, 1.2; OS sec:certs, 2026-12-04).

  wl NAME OUT                write the column-letter window table of a window set (full, A3,
                             classes:PATH) for csrc/open_strip.c
  mn DUMP W                  Myhill-Nerode counts of the exact longest-path potential P on the core
                             (dump written by open_strip): for each cut j, the number of distinct
                             prefixes u_0..u_{j-1}, of distinct residual domains (unweighted classes)
                             and of residual functions y -> P(xy) up to an additive constant
                             (weighted classes)

A deterministic weighted automaton reading the row pair left to right needs at least the weighted
count of states after j letters.  Saturation in w at fixed distance from the edges supports a
finite-state certificate (OS conj:FS); growth like the prefix count warns against it."""
import os
import sys
from collections import defaultdict

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))


def wl(name, out):
    from gol_density import strips as S
    tab = np.zeros(1 << 18, np.uint8)
    for c in S.window_set(name):
        l, m, r = S.window_letters(int(c))
        tab[(l << 12) | (m << 6) | r] = 1
    tab.tofile(out)
    print(f'{name}: {int(tab.sum())} windows -> {out}')


def load(path):
    with open(path, 'rb') as fh:
        n = int(np.frombuffer(fh.read(8), np.uint64)[0])
        rec = np.frombuffer(fh.read(12 * n), dtype=np.dtype([('u', '<u8'), ('p', '<i4')]))
    return rec['u'].astype(np.uint64), rec['p'].astype(np.int64)


def mn(path, w):
    u, p = load(path)
    nc = w + 2
    print(f'{path}: {len(u)} core states, P in [{p.min()}, {p.max()}]')
    print(' cut  prefixes  domains  weighted   (weighted classes up to an additive constant)')
    for j in range(1, nc):
        pre = u & np.uint64((1 << (4 * j)) - 1)
        suf = u >> np.uint64(4 * j)
        groups = defaultdict(list)
        for a, b, c in zip(pre.tolist(), suf.tolist(), p.tolist()):
            groups[a].append((b, c))
        dom, wcl = set(), set()
        for a, lst in groups.items():
            lst.sort()
            m = min(c for _, c in lst)
            dom.add(tuple(b for b, _ in lst))
            wcl.add(tuple((b, c - m) for b, c in lst))
        print(f' {j:3d}  {len(groups):8d}  {len(dom):7d}  {len(wcl):8d}')


if __name__ == '__main__':
    cmd, a = sys.argv[1], sys.argv[2:]
    if cmd == 'wl':
        wl(a[0], a[1])
    elif cmd == 'mn':
        mn(a[0], int(a[1]))

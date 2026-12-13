"""B.13 (2026-12-13): does the start state of the extension skeleton simulate every state?  Pairs (k, run from
start) over common letters; a violation is a letter that kills the run from start but not k.  Zero
violations means a word that dies from the start dies from every state (restarts create no new words).
usage: python3 search/strip_start_simulates.py DEPTH"""
import json, os, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
from gol_density import pairwin, strips as S
depth = int(sys.argv[1])
base = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'hpc/units/data/support_A2D_3x10.json'))))]
W = np.intersect1d(pairwin.class_members(base), np.flatnonzero(pairwin.admissible_table()))
for name, sk in [('up', S.extension_skeleton(W, depth, 'up')), ('down', S.extension_skeleton(W, depth, 'down')),
                 ('product', S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down')))]:
    tab = S.skeleton_table(sk).astype(np.int64)
    K = tab.shape[0]
    # pairs (k1, k2) reachable from (k, 0): k1 any state, k2 the run from start on the same letters
    seen = set((k, 0) for k in range(K))
    stack = list(seen)
    viol = 0
    while stack:
        k1, k2 = stack.pop()
        for g in range(16):
            a, b = tab[k1, g], tab[k2, g]
            if a < 0:
                continue
            if b < 0:
                viol += 1
                continue
            if (a, b) not in seen:
                seen.add((a, b)); stack.append((a, b))
    print(f'depth {depth} {name}: K {K}, {len(seen)} pairs, violations (a state survives a letter that kills the run from start): {viol}')

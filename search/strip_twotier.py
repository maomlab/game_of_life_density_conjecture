"""F.2 probe (2026-12-12): a two-tier (reset) skeleton for a sector A plus defect classes X.

Deep tier: the depth-D extension automata (up, down) of the sector A alone, each wrapped in `reset`:
where the A-automaton would reject (the letters cannot extend inside A, i.e. a defect is near) it
restarts from its start state.  It never rejects, so it is pure memory.  Shallow tier: the depth-D2
extension automata of A u X, which carry the soundness.  The product of the four is a sound skeleton
for configurations with windows in A u X; its table is saved for `strip_kappa.py` (SKEL_TABLE), which
measures the defect cost kappa(X) on it.  Compare with kappa on the plain depth-D and depth-D2
skeletons of A u X: if the two-tier kappa is near the deep one, forgetting the deep memory at defects
costs little, and a shallow defect tier suffices [SR F.2].

usage: [EXT_CACHE_DIR=...] python3 search/strip_twotier.py SECTOR.json X_HEX[,X_HEX...] D D2 OUT_TABLE.npy
(SECTOR.json: the classes of A; classes of X in it are removed from A)"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
from strip_split_size import reset  # noqa: E402


def main(sector_json, xs, d, d2, out):
    d, d2 = int(d), int(d2)
    t0 = time.time()
    canon = pairwin.canon_table()
    adm = np.flatnonzero(pairwin.admissible_table())
    X = sorted({int(canon[int(x, 16)]) for x in xs.split(',')})
    A = sorted({int(canon[int(c)]) for c in json.load(open(sector_json))} - set(X))
    WA = np.intersect1d(pairwin.class_members(A), adm)
    W = np.intersect1d(pairwin.class_members(A + X), adm)
    parts = [reset(S.extension_skeleton(WA, d, 'up')), reset(S.extension_skeleton(WA, d, 'down')),
             S.extension_skeleton(W, d2, 'up'), S.extension_skeleton(W, d2, 'down')]
    print(f'A {len(A)} classes ({len(WA)} windows), X {[hex(x) for x in X]}, A u X {len(W)} windows; '
          f'parts K {[int(p.K) for p in parts]} ({time.time() - t0:.0f}s)', flush=True)
    sk = S.product_skeleton(*parts)
    tab = S.skeleton_table(sk)
    np.save(out, tab)
    print(f'two-tier skeleton E{d}(A)o x E{d2}(A u X): K = {tab.shape[0]} -> {out} ({time.time() - t0:.0f}s)', flush=True)


if __name__ == '__main__':
    main(*sys.argv[1:])

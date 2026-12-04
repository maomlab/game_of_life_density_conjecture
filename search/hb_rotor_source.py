"""Local absorption without rotors (ROADMAP 0.5, OS conj:RF): repair the still-life rule with rotors
as free sources (2026-12-03).

HB for every *rotor-free* finite set Q follows from a flow phi (values in {-1, 0, 1} half-units) with
div phi >= q at every cell that is not a rotor; rotors carry no condition.  Summing over a rotor-free
Q gives q(Q) <= |dQ|.  By the proved theorem the still-life rule phi1 already meets the condition at
every cell whose 21-cell plus has no rotor, so its shortfall lies within distance 2 of a rotor.  This
script asks how far that shortfall must travel when the repair paths may end at a rotor (unbounded
absorption) as well as at a cell with surplus: the least K such that paths of length <= K repair it,
with the capacities of hb_repair.py.  A small uniform K is evidence that a local rule exists (the
rule could then be found by LP, as the still-life rule was).
usage (from search/): [HALF=1] [NMAX=30] python3 hb_rotor_source.py [MAXCELLS [KMAX [WORKERS]]]"""
import sys
import time
from collections import Counter

import numpy as np

import hb_p2_data_rule as D
import hb_repair as HR


def least_k(args):
    A, B, kmax = args
    S, q, H, V, div = HR.charges(A, B)
    rot = (A != B)
    need = (q > div) & ~rot
    if not need.any():
        return 0, A.shape, 0
    big = 4 * int(np.maximum(0, q - div).sum()) + 8
    q2 = q.copy()
    div2 = div.copy()
    # rotors: no condition (shortfall ignored) and unbounded absorption
    q2[rot] = -big + div[rot]                   # d+ = 0 and d- = big at rotors
    for K in range(1, kmax + 1):
        ok, tot = HR.repair_feasible(q2, H, V, div2, K)
        if ok is None:
            return ('undecided', K), A.shape, tot
        if ok:
            return K, A.shape, tot
    return None, A.shape, tot


def main(maxcells, kmax, workers=3, half_only=False, nmax=30):
    from multiprocessing import Pool
    t0 = time.time()
    dist = Counter()
    todo = [(A, B, kmax) for A, B in D.configs(nmax, half_only=half_only) if A.size <= maxcells]
    with Pool(workers) as pool:
        for i, (K, shape, tot) in enumerate(pool.imap_unordered(least_k, todo, chunksize=16)):
            dist[K] += 1
            if (i + 1) % 2000 == 0:
                print(f"  {i + 1}/{len(todo)}: {dict(sorted(dist.items(), key=str))} ({time.time() - t0:.0f}s)", flush=True)
    print(f"{len(todo)} period-2 configurations ({'density 1/2' if half_only else 'all'}; arrays <= {maxcells} "
          f"cells), {time.time() - t0:.0f}s")
    print(f"  least K with rotors as free sources (0: no shortfall at a non-rotor cell; None: > {kmax}): "
          f"{dict(sorted(dist.items(), key=str))}", flush=True)


if __name__ == '__main__':
    import os
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 300, int(sys.argv[2]) if len(sys.argv) > 2 else 4,
         int(sys.argv[3]) if len(sys.argv) > 3 else 3, half_only=os.environ.get('HALF') == '1', nmax=int(os.environ.get('NMAX', 30)))

"""Option A: are the words of a thin fake realizable?  (Realizability cuts.)

For the support words of an extreme thin pseudo-measure (logs/thin_vertex_3K_TAG.json, from
p2_thin_vertex.py or p2_rot_vertex.py), test whether each 3 x k word (both phases) extends to a
valid period-2 patch of the (3 + 2r) x (k + 2r) box around it: both Life equations at every cell
whose 3 x 3 neighbourhood lies in the box (gadget/p2sat.py, one incremental solver per r, the
word as assumptions).  A word that does not extend occurs in no period-2 configuration, so removing
it from the thin LP is sound; the fake loses that mass.
usage: python3 p2_word_extend.py logs/thin_vertex_3K_TAG.json [RMAX]   (run from search/)"""
import json
import sys
import time
import numpy as np
sys.path.insert(0, 'gadget')
import p2sat as ps


def main():
    d = json.load(open(sys.argv[1]))
    rmax = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    W = np.array(d['words'])
    mass = np.array(d['mass'])
    k = W.shape[1]
    tot = mass.sum()
    alive = np.ones(len(W), dtype=bool)
    for r in range(1, rmax + 1):
        t0 = time.time()
        m = ps.Model()
        cells = [(x, y) for x in range(-1 - r, 2 + r) for y in range(-r, k + r)]
        m.free(cells)
        m.constrain([(x, y) for x in range(-r, 1 + r) for y in range(1 - r, k - 1 + r)])
        for n in np.flatnonzero(alive):
            pin = {(t, i - 1, j): (int(W[n, j]) >> (i + 3 * t)) & 1 for j in range(k) for i in range(3) for t in (0, 1)}
            if not m.solve(pin):
                alive[n] = False
        m.close()
        print(f"r = {r} (box {3 + 2 * r} x {k + 2 * r}): {int((~alive).sum())} of {len(W)} support words do not "
              f"extend, mass {mass[~alive].sum() / tot:.4f} ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main()

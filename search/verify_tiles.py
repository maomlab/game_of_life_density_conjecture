"""Independent check of a tile pair from entropy_tiles.py: random arrangements on tori are period-2
with #S = #D.  usage: python3 verify_tiles.py 'row/row/...' 'row/row/...'  (S . a b)"""
import sys
import numpy as np
from hb_discrepancy import life_step


def gens(rows):
    A = np.array([[1 if ch in "Sa" else 0 for ch in r] for r in rows])
    B = np.array([[1 if ch in "Sb" else 0 for ch in r] for r in rows])
    return A, B


def main(x, y, trials=300, seed=0):
    T = [gens(x.split('/')), gens(y.split('/'))]
    rng = np.random.default_rng(seed)
    ok = 0
    for _ in range(trials):
        m, n = rng.integers(1, 8, 2)
        ch = rng.integers(0, 2, (m, n))
        A = np.block([[T[ch[i, j]][0] for j in range(n)] for i in range(m)])
        B = np.block([[T[ch[i, j]][1] for j in range(n)] for i in range(m)])
        ok += bool((life_step(A) == B).all() and (life_step(B) == A).all()
                   and (A & B).sum() == ((1 - A) & (1 - B)).sum())
    print(f"{ok}/{trials} random arrangements (up to 7 x 7 tiles, random choices) are period-2 with #S = #D")


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])

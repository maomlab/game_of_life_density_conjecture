"""Does an explicit automaton (SKEL_TABLE) ever reject a row pair of a genuine period-2 configuration?  It must not (2026-12-25).

Random soups on small tori run until they repeat with period 1 or 2, plus stripes and the ground-state witnesses.  Every row pair is read
from above and from below, in both directions and in both orders of the generations, from the start state, over several turns.
Also prints the forbidden words (words_all) and checks each again by a separate search over plain tuples.
usage: python3 search/strip_table_genuine.py TABLE.npz [SECONDS]"""
import json
import os
import sys
import time

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def life(x):
    n = sum(np.roll(x, (i, j), (-2, -1)) for i in (-1, 0, 1) for j in (-1, 0, 1)) - x
    return ((n == 3) | ((x == 1) & (n == 2))).astype(np.int8)


def rejects(tab, A, B, turns=4):
    """Number of rejected row pairs; A, B [N, H, W] the two generations."""
    bad = tot = 0
    for P, Q in ((A, B), (B, A)):
        for d in (1, -1):
            for up in (1, -1):
                o, i = (np.roll(P, up, 1), np.roll(Q, up, 1)), (P, Q)
                w = (o[0] + 2 * i[0] + 4 * o[1] + 8 * i[1])[:, :, ::d].reshape(-1, P.shape[2]).astype(np.int64)
                s, ok = np.zeros(len(w), dtype=np.int64), np.ones(len(w), dtype=bool)
                for _ in range(turns):
                    for c in range(w.shape[1]):
                        t = tab[s, w[:, c]]
                        ok &= t >= 0
                        s = np.maximum(t, 0)
                bad, tot = bad + int((~ok).sum()), tot + len(w)
    return bad, tot


def ends(word, k):
    """True if the word has no k rows outside it: depth-first over single columns, written independently of strip_words.extendable."""
    cell = lambda g, r, t: (g >> (2 * t + (1 - r))) & 1   # noqa: E731  r = 0 inner, 1 outer
    get = lambda j, col, r, t: cell(word[j], r, t) if r < 2 else (col >> (2 * (r - 2) + t)) & 1   # noqa: E731
    live = {(u, v) for u in range(4 ** k) for v in range(4 ** k)}
    for j in range(2, len(word)):
        nxt = set()
        for x in range(4 ** k):
            for u, v in live:
                if (v, x) in nxt:
                    continue
                good = True
                for r in range(1, k + 1):
                    for t in (0, 1):
                        cs = [get(j - 2, u, q, t) + get(j - 1, v, q, t) + get(j, x, q, t) for q in (r - 1, r, r + 1)]
                        me = get(j - 1, v, r, t)
                        n = sum(cs) - me
                        if int(n == 3 or (me and n == 2)) != get(j - 1, v, r, 1 - t):
                            good = False
                            break
                    if not good:
                        break
                if good:
                    nxt.add((v, x))
        live = nxt
        if not live:
            return True
    return False


def main():
    z = np.load(sys.argv[1])
    tab, limit = z['tab'].astype(np.int64), float(sys.argv[2]) if len(sys.argv) > 2 else 30
    rng, t0, bad, tot, n = np.random.default_rng(1), time.time(), 0, 0, 0
    while time.time() - t0 < limit:
        H, W = rng.integers(3, 17, 2)
        x = (rng.random((400, H, W)) < rng.uniform(.2, .6)).astype(np.int8)
        for _ in range(300):
            x = life(x)
        y = life(x)
        ok = (life(y) == x).all((1, 2)) & x.any((1, 2))
        if ok.any():
            b, t = rejects(tab, x[ok], y[ok])
            bad, tot, n = bad + b, tot + t, n + int(ok.sum())
    print(f'{n} genuine configurations, {tot} row pairs read: {bad} rejected', flush=True)
    for name in ('all_admissible',):
        for a in (np.tile([[1, 0]], (6, 3)), np.tile([[1], [0]], (3, 6))):   # stripes of density 1/2, both ways
            a = a[None].astype(np.int8)
            assert (life(a) == a).all()
            print('stripes: rejected', rejects(tab, a, a)[0])
    words = z['words_all'] if 'words_all' in z.files else np.zeros((0, 24), int)
    print(len(words), 'forbidden words, widths', np.bincount((words >= 0).sum(1)).tolist() if len(words) else [])
    t0, done, k3 = time.time(), 0, 0
    for w in words:
        w = [int(g) for g in w if g >= 0]
        f = [((g & 5) << 1) | ((g >> 1) & 5) for g in w]
        if any(ends(v, k) for k in (1, 2) for v in (w, f)):
            done += 1
        else:
            k3 += 1
        if time.time() - t0 > limit:
            break
    print(f'{done} confirmed with 1 or 2 rows, {k3} need 3 rows (not repeated here), of {len(words)}')


if __name__ == '__main__':
    main()

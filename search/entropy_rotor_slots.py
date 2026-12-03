"""Positive entropy carried by period-2 oscillators with rotors (2026-12-03).

Family (7,4) has a rotor-carrying component of its critical graph with growth rate 1.0251
(`closure_ground_states.py`); its 56-cycles unfold to 14 x 8 blocks (`entropy_family_rotor.py`).
In such a block, rows 1 and 8 consist of four-cell units "xyzS": a three-cell slot followed by a
stator, and every slot reads either "aSb" (rotor, stator, rotor) or "S.S" (stator, dead, stator);
both have #S - #D = 1.  Claim: every slot of the plane can be set independently.

Proof (a finite check).  The two slot rows of a block are 7 rows apart, and slots in a row are 3
cells wide with one stator between them.  The period-2 rule at a cell involves only cells within
distance 1, so it meets the slots of at most one slot row and at most two adjacent slots of it.
There are four kinds of adjacent pair (within a block or across a block boundary, in row 1 or row
8), and the patterns 1100 and 0110 of a slot row with four slots (a 14 x 16 torus) between them
show all four states of each kind.  So it suffices that the four tori with patterns {1100, 0110}
in row 1 and {1100, 0110} in row 8 obey the rule, checked here by direct simulation.
Consequence: on the n x n torus (14, 8 | n) there are 2^(n^2/28) such configurations, all of
density exactly 1/2, each with between 3/7 and 1/2 of its cells rotors.  So the period-2
oscillators with rotors at positive density have entropy at least log 2 / 28 per cell, the bound
the still-life tiles of `entropy_tiles.py` give.  As a control, 40 random slot patterns on a
126 x 88 torus are checked too.
usage (from search/): python3 entropy_rotor_slots.py"""
import itertools

import networkx as nx
import numpy as np
from scipy.signal import convolve2d

import closure_ground_states as CG

K = np.ones((3, 3), int)
K[1, 1] = 0


def life(A):
    nb = convolve2d(A, K, mode='same', boundary='wrap')
    return ((nb == 3) | ((A == 1) & (nb == 2))).astype(np.uint8)


def ok(A, B):
    return bool((life(A) == B).all() and (life(B) == A).all())


def block():
    a, b, r = 7, 4, 11
    n = 2 * r
    u, v = CG.load(a, b)
    G = nx.DiGraph()
    G.add_edges_from(zip(u.tolist(), v.tolist()))
    rot = {s: bool(((s & ((1 << n) - 1)) ^ (s >> n)) & 1) for s in G}
    for comp in nx.strongly_connected_components(G):
        H = G.subgraph(comp)
        if H.number_of_edges() > H.number_of_nodes() and any(rot[s] for s in comp):
            c = next(c for c in nx.simple_cycles(H) if len(c) == 56)
            X = CG.unfold(c, a, b, r)
            return X[0][:14, :8].copy(), X[1][:14, :8].copy()


def build(XA, XB, reps, state):
    """Tile the block and set slot (block bi, bj; row 1 or 8; slot k = 0, 1) to aSb if state(...)."""
    A, B = np.tile(XA, reps), np.tile(XB, reps)
    for bi in range(reps[0]):
        for bj in range(reps[1]):
            for rr in (1, 8):
                for k in (0, 1):
                    i, j = bi * 14 + rr, bj * 8 + 4 * k
                    if state(bi, bj, rr, k):
                        A[i, j:j + 3], B[i, j:j + 3] = [1, 1, 0], [0, 1, 1]
                    else:
                        A[i, j:j + 3], B[i, j:j + 3] = [1, 0, 1], [1, 0, 1]
    return A, B


def main():
    XA, XB = block()
    ch = lambda i, j: 'S' if XA[i, j] and XB[i, j] else '.' if not XA[i, j] and not XB[i, j] else 'a' if XA[i, j] else 'b'
    print("14 x 8 block of family (7,4) (one 56-cycle of the rotor component):")
    for i in range(14):
        print(f"  {i:2d} {''.join(ch(i, j) for j in range(8))}")
    for rr in (1, 8):
        assert ch(rr, 3) == 'S' and ch(rr, 7) == 'S'
        assert all(''.join(ch(rr, j) for j in range(s, s + 3)) in ('aSb', 'S.S') for s in (0, 4))
    pats = ([1, 1, 0, 0], [0, 1, 1, 0])
    allok = True
    for p1, p8 in itertools.product(pats, pats):
        A, B = build(XA, XB, (1, 2), lambda bi, bj, rr, k: (p1 if rr == 1 else p8)[2 * bj + k])
        good = ok(A, B)
        allok &= good
        print(f"row 1 pattern {p1}, row 8 pattern {p8} (14 x 16 torus): rule holds {good}; "
              f"stators {int((A & B).sum())}, dead {int(((1 - A) & (1 - B)).sum())}, rotors {int((A != B).sum())}")
    for s in (0, 1):
        A, B = build(XA, XB, (1, 1), lambda *x: s)
        print(f"all slots {'aSb' if s else 'S.S'}: rule holds {ok(A, B)}, rotors {int((A != B).sum())} of {A.size}")
    rng = np.random.default_rng(3)
    rnd = all(ok(*build(XA, XB, (9, 11), lambda *x: rng.random() < 0.5)) for _ in range(40))
    print(f"control, 40 random slot patterns on a 126 x 88 torus: all obey the rule {rnd}")
    print(f"every slot independent: {allok}; entropy >= 4 log 2 / 112 = log 2 / 28 per cell, "
          f"carried by oscillators with rotors on 3/7 to 1/2 of their cells")


if __name__ == '__main__':
    main()

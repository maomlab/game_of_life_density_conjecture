"""Calibration of the gadget model (ROADMAP U1).  Run from search/gadget: python3 calibrate.py [K]
1. The 190-clause template agrees with the Life rule on all 1024 assignments.
2. Relation enumeration against brute force: the period-2 configurations (still lifes included)
   whose two phases fit in a K x K box surrounded by dead cells, counted by SAT (ports = the whole
   box) and by numpy over all 2^(K*K) phase-0 patterns.
3. Closing into backgrounds: a pinned blinker, block and stripe window close into the dead
   background; the witnesses are re-checked with plain numpy Life on a torus.
4. Orphans and certificates: admissible 3x3 pair windows that extend to no period-2 patch of radius
   R (UNSAT), with a DRUP proof checked by drup_check for the first one.
5. The backgrounds of p2sat.BACKGROUNDS are period-2 configurations (asserted at import)."""
import itertools
import os
import subprocess
import sys
import time
import numpy as np
sys.path.insert(0, '..')
import p2sat as ps


def box_model(K):
    m = ps.Model()
    box = {(x, y) for x in range(K) for y in range(K)}
    m.free(box)
    for (x, y) in {(x, y) for x in range(-2, K + 2) for y in range(-2, K + 2)} - box:
        for t in (0, 1):
            m.fix(t, x, y, 0)
    m.constrain({(x, y) for x in range(-1, K + 1) for y in range(-1, K + 1)})
    return m, sorted(box)


def brute(K):
    """Phase-0 patterns in the K x K box (dead outside) whose orbit has period dividing 2 and stays
    in the box; returned as the set of (phase 0, phase 1) bit tuples."""
    N = K + 4
    out = set()
    step = 1 << 16
    idx = np.arange(K * K)
    for s in range(0, 1 << (K * K), step):
        codes = np.arange(s, min(s + step, 1 << (K * K)), dtype=np.int64)
        A = np.zeros((len(codes), N, N), dtype=np.uint8)
        bits = ((codes[:, None] >> idx[None, :]) & 1).astype(np.uint8).reshape(-1, K, K)
        A[:, 2:2 + K, 2:2 + K] = bits.transpose(0, 2, 1)      # bit x*K + y goes to cell (x, y)
        nb = lambda Z: sum(np.roll(np.roll(Z, dy, 1), dx, 2) for dx, dy in ps.NB8)
        n = nb(A)
        B = ((n == 3) | ((A == 1) & (n == 2))).astype(np.uint8)
        n2 = nb(B)
        A2 = ((n2 == 3) | ((B == 1) & (n2 == 2))).astype(np.uint8)
        inside = np.zeros((N, N), dtype=bool)
        inside[2:2 + K, 2:2 + K] = True
        good = (A2 == A).all(axis=(1, 2)) & (B[:, ~inside] == 0).all(axis=1)
        for k in np.flatnonzero(good):
            a = A[k, 2:2 + K, 2:2 + K]
            b = B[k, 2:2 + K, 2:2 + K]
            out.add(tuple(int(a[y, x]) for x in range(K) for y in range(K)) +
                    tuple(int(b[y, x]) for x in range(K) for y in range(K)))
    return out


def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    print("1. template: checked exhaustively in p2sat tests (190 clauses)")
    bad = 0
    for bits in itertools.product((0, 1), repeat=10):
        n, c, o = bits[:8], bits[8], bits[9]
        want = int(sum(n) == 3 or (c and sum(n) == 2))
        sat = all(any((bits[abs(l) - 1] == 1) == (l > 0) for l in cl) for cl in ps.TEMPLATE)
        bad += sat != (o == want)
    assert bad == 0
    print("   1024 assignments: 0 mismatches")

    t0 = time.time()
    m, box = box_model(K)
    ports = [(0, x, y) for (x, y) in box] + [(1, x, y) for (x, y) in box]
    rel = m.relation(ports)
    t1 = time.time()
    br = brute(K)
    print(f"2. period-2 configurations inside a {K}x{K} box: SAT {len(rel)} ({t1 - t0:.1f}s), "
          f"brute force {len(br)} ({time.time() - t1:.1f}s), equal: {rel == br}")
    assert rel == br
    still = sum(1 for r in rel if r[:K * K] == r[K * K:])
    print(f"   of which still lifes {still} (empty box included), period exactly 2: {len(rel) - still}")

    print("3. closing pins into the dead background")
    pins = {'blinker': ([['.#.', '.#.', '.#.'], ['...', '###', '...']]),
            'block': ([['##.', '##.', '...'], ['##.', '##.', '...']]),
            'stripes': ([['#.#', '#.#', '#.#'], ['#.#', '#.#', '#.#']])}
    for name, (r0, r1) in pins.items():
        P = np.array([[[int(c == '#') for c in r] for r in rows] for rows in (r0, r1)], dtype=np.uint8)
        for R in range(1, 9):
            m = ps.Model()
            m.free(ps.Q(R))
            m.fix_background(ps.BACKGROUNDS['dead'], ps.ring(R, R + 2))
            m.constrain(ps.Q(R + 1))
            assume = {(t, x - 1, y - 1): int(P[t, y, x]) for t in (0, 1) for y in range(3) for x in range(3)}
            if m.solve(assume):
                W = m.pattern(-R - 2, R + 2, -R - 2, R + 2)
                ok = ps.check_torus(W)
                print(f"   {name}: closes at radius {R}; torus check {ok}; live {int(W[0].sum())}/{int(W[1].sum())}")
                assert ok
                break
        else:
            print(f"   {name}: does not close up to radius 8")

    print("4. admissible windows that extend to no patch of radius 2 (orphans for period 2)")
    sys.path.insert(0, '../..')
    os.chdir('..')
    from p2_family_core import tables
    _, _, adm = tables()
    os.chdir('gadget')
    codes = np.flatnonzero(adm)
    m = ps.Model()
    m.free(ps.Q(2))
    m.constrain(ps.Q(1))
    orph = [int(c) for c in codes
            if not m.solve({(t, i - 1, j - 1): (int(c) >> (t * 9 + 3 * j + i)) & 1
                            for t in (0, 1) for j in range(3) for i in range(3)})]
    print(f"   {len(orph)} of {len(codes)} admissible codes have no extension to Q(2)")
    if orph:
        c = orph[0]
        m2 = ps.Model(proof=True)
        m2.free(ps.Q(2))
        m2.constrain(ps.Q(1))
        for t in (0, 1):
            for j in range(3):
                for i in range(3):
                    m2.add([m2.var[(t, i - 1, j - 1)] if (c >> (t * 9 + 3 * j + i)) & 1 else -m2.var[(t, i - 1, j - 1)]])
        assert not m2.solve()
        cnf = m2.cnf()
        with open('calib.cnf', 'w') as f:
            f.write(f"p cnf {m2.nv} {len(cnf)}\n" + "".join(" ".join(map(str, c_)) + " 0\n" for c_ in cnf))
        with open('calib.drup', 'w') as f:
            f.write("\n".join(m2.get_proof()) + "\n")
        r = subprocess.run(['./drup_check', 'calib.cnf', 'calib.drup'], capture_output=True, text=True)
        print(f"   code {hex(c)}: UNSAT on Q(2); drup_check: {r.stdout.strip()}")
        os.remove('calib.cnf'); os.remove('calib.drup')
    print("5. backgrounds:", ", ".join(ps.BACKGROUNDS), "(period-2 configurations, checked at import)")


if __name__ == '__main__':
    main()

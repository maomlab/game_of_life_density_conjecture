"""U2b: closing radii of larger pins cut from real density-1/2 period-2 oscillators.

The density-1/2 cycles of a translation family (a, b) (fam_tight ... CYCLES; e.g.
logs/famtight/cyc_A1_74.bin for (7, 4), whose period-176 oscillator needed the A2 classes) are
rebuilt as in fam_cycles_check.py: words x, y of length L with cell (i, j) at index b i - a j mod L.
Every K x K patch (one per index, deduplicated up to the 8 symmetries and the phase exchange) is
pinned at the centre and closed into a background as in close_radius.py (variables on Q(R),
background beyond, both equations on Q(R + 1)), for R up to RMAX.  A patch that does not close is a
candidate for a structure that a finite pin forces to be infinite.
usage (from search/gadget): [K=5] [RMAX=10] [MAXC=50] python3 close_patches.py A B CYCLES [BG ...]"""
import os
import sys
import time
import networkx as nx
import numpy as np
sys.path.insert(0, '..')
import p2sat as ps

K = int(os.environ.get('K', '5'))
RMAX = int(os.environ.get('RMAX', '10'))
MAXC = int(os.environ.get('MAXC', '50'))
OFF8 = [(di, dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj]


def oscillators(a, b, path):
    pr = np.fromfile(path, dtype=np.uint64).reshape(-1, 2)
    G = nx.DiGraph()
    G.add_edges_from((int(u), int(v)) for u, v in pr)
    NB = 2 * (abs(a) + abs(b))
    out = []
    for comp in nx.strongly_connected_components(G):
        H = G.subgraph(comp)
        for n, cyc in enumerate(nx.simple_cycles(H)):
            if n >= MAXC:
                break
            x = np.array([int(s) & 1 for s in cyc], dtype=np.uint8)
            y = np.array([(int(s) >> NB) & 1 for s in cyc], dtype=np.uint8)
            out.append((x, y))
    return out


def patch(x, y, a, b, n0):
    """K x K patch P[t, j, i] with its centre at index n0."""
    L = len(x)
    P = np.zeros((2, K, K), dtype=np.uint8)
    h = K // 2
    for j in range(K):
        for i in range(K):
            m = (n0 + b * (i - h) - a * (j - h)) % L
            P[0, j, i], P[1, j, i] = x[m], y[m]
    return P


def canon(P):
    best = None
    for Q in (P, P[::-1]):                     # phase exchange
        for k in range(4):
            R = np.rot90(Q, k, axes=(1, 2))
            for S in (R, R[:, :, ::-1]):
                key = S.tobytes()
                if best is None or key < best:
                    best = key
    return best


def check(x, y, a, b):
    L = len(x)
    nb = lambda w, n: sum(int(w[(n + b * di - a * dj) % L]) for di, dj in OFF8)
    life = lambda c, k: int(k == 3 or (c and k == 2))
    return all(life(x[n], nb(x, n)) == y[n] and life(y[n], nb(y, n)) == x[n] for n in range(L))


def main():
    a, b, path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    bgs = sys.argv[4:] or ['dead', 'vstripes', 'hstripes']
    t0 = time.time()
    osc = oscillators(a, b, path)
    pins = {}
    for k, (x, y) in enumerate(osc):
        assert check(x, y, a, b)
        for n0 in range(len(x)):
            P = patch(x, y, a, b, n0)
            pins.setdefault(canon(P), (k, n0, P))
    print(f"family ({a},{b}): {len(osc)} density-1/2 cycles (periods {sorted({len(x) for x, _ in osc})}), "
          f"{len(pins)} distinct {K}x{K} patches up to symmetry ({time.time() - t0:.0f}s)", flush=True)
    h = K // 2
    todo = {key: v for key, v in pins.items()}
    radius = {key: {} for key in pins}
    for name in bgs:
        G = ps.BACKGROUNDS[name]
        left = dict(todo)
        for R in range(h, RMAX + 1):
            t1 = time.time()
            done = set()
            for oy in range(G.shape[1]):
                for ox in range(G.shape[2]):
                    m = ps.Model()
                    m.free(ps.Q(R))
                    m.fix_background(G, ps.ring(R, R + 2), ox, oy)
                    m.constrain(ps.Q(R + 1))
                    for key, (k, n0, P) in left.items():
                        if key in done:
                            continue
                        assume = {(t, i - h, j - h): int(P[t, j, i]) for t in (0, 1) for j in range(K) for i in range(K)}
                        if m.solve(assume):
                            done.add(key)
                            radius[key][name] = R
                    m.close()
            for key in done:
                left.pop(key)
            print(f"  {name}: radius {R}: {len(done)} closed, {len(left)} open ({time.time() - t1:.0f}s)", flush=True)
            if not left:
                break
    never = [key for key in pins if not radius[key]]
    print(f"patches closing into no background up to radius {RMAX}: {len(never)} of {len(pins)}", flush=True)
    for key in never[:10]:
        k, n0, P = pins[key]
        print(f"  cycle {k} (period {len(osc[k][0])}), index {n0}:")
        for t in (0, 1):
            print("\n".join("    " + "".join('#' if v else '.' for v in row) for row in P[t]))
            print()


if __name__ == '__main__':
    main()

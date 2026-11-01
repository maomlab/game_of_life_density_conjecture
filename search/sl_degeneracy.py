"""How degenerate is the maximum density 1/2 of still lifes?  (Packing analogy: the optimum is
unique for E8 / Leech, where Fourier bounds are sharp, but has stacking freedom in dimension 3,
where they are not.)

Still lifes on the cylinder Z/w x Z: the rows r_i in {0,1}^w (cyclic) form a walk in the graph on
pairs (r_{i-1}, r_i), with an edge to (r_i, r_{i+1}) when every cell of r_i is stable.  The
weight of the edge is the density of r_i.  The maximum mean weight of a cycle is 1/2 (Elkies;
attained by horizontal stripes), and the density-1/2 still lifes on the cylinder are exactly the
cycles of the *tight graph*: the edges with pi(u) + w(e) - 1/2 = pi(v) for a potential pi with no
edge above that line.  The number of density-1/2 still lifes of length L on the torus Z/w x Z/L is
tr(A^L), so it grows like rho(A)^L; h(w) = log rho / w is the entropy per cell.
usage: python3 sl_degeneracy.py wmax"""
import sys
import time
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spl


def rot(x, s, w):
    return ((x << s) | (x >> (w - s))) & ((1 << w) - 1) if s else x


def stable_edges(w):
    """all triples (a, b, c) such that every cell of row b is stable between rows a and c
    (cyclic), one row a at a time to save memory"""
    n = 1 << w
    R = np.arange(n, dtype=np.int16)
    b = R[:, None]; c = R[None, :]
    bits = [((R >> j) & 1).astype(np.int8) for j in range(w)]
    out = []
    for a in range(n):
        ok = np.ones((n, n), dtype=bool)
        for j in range(w):
            jm, jp = (j - 1) % w, (j + 1) % w
            ca = ((a >> jm) & 1) + ((a >> j) & 1) + ((a >> jp) & 1)
            cnt = (ca + bits[jm][:, None] + bits[jp][:, None]
                   + bits[jm][None, :] + bits[j][None, :] + bits[jp][None, :])
            cur = bits[j][:, None]
            ok &= np.where(cur == 1, (cnt == 2) | (cnt == 3), cnt != 3)
        B_, C_ = np.nonzero(ok)
        out.append((np.full(len(B_), a, dtype=np.int64), B_.astype(np.int64), C_.astype(np.int64)))
    return [np.concatenate(x) for x in zip(*out)]


def analyse(w):
    t0 = time.time()
    n = 1 << w
    A_, B_, C_ = stable_edges(w)
    src = A_ * n + B_
    dst = B_ * n + C_
    pop = np.array([bin(x).count("1") for x in range(n)])
    # reduced integer weights: 2 * popcount(b) - w  (<= 0 on average along every cycle)
    wt = 2 * pop[B_] - w
    V = n * n
    pi = np.zeros(V, dtype=np.int64)
    for it in range(10 * V):
        cand = pi[src] + wt
        new = pi.copy()
        np.maximum.at(new, dst, cand)
        if np.array_equal(new, pi):
            break
        pi = new
    else:
        raise RuntimeError("no convergence")
    tight = pi[src] + wt == pi[dst]
    A = sp.csr_matrix((np.ones(tight.sum()), (src[tight], dst[tight])), shape=(V, V))
    # restrict to nodes on tight cycles: iterate removing sources / sinks
    alive = np.ones(V, dtype=bool)
    while True:
        Ar = A[alive][:, alive]
        indeg = np.asarray(Ar.sum(0)).ravel(); outdeg = np.asarray(Ar.sum(1)).ravel()
        keep = (indeg > 0) & (outdeg > 0)
        if keep.all():
            break
        idx = np.nonzero(alive)[0]
        alive[idx[~keep]] = False
    Ar = A[alive][:, alive].astype(float)
    nodes = alive.sum()
    if nodes == 0:
        return w, 0, 0.0, time.time() - t0
    if nodes <= 2000:
        ev = np.linalg.eigvals(Ar.toarray())
        rho = max(abs(ev))
    else:
        rho = abs(spl.eigs(Ar, k=1, which="LM", return_eigenvectors=False)[0])
    return w, int(nodes), rho, time.time() - t0


if __name__ == "__main__":
    wmax = int(sys.argv[1])
    print(" w  tight-cycle nodes   rho(A)    log(rho)/w")
    for w in range(2, wmax + 1):
        w_, nodes, rho, dt = analyse(w)
        h = np.log(rho) / w if rho > 0 else float("nan")
        print(f"{w:2d}  {nodes:10d}   {rho:10.5f}   {h:.5f}   ({dt:.0f}s)", flush=True)

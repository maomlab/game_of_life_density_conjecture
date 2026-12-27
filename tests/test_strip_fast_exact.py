"""The exact stage on the GPU (search/strip_fast_exact.py) and the solver on the nearly tight rows (FL.solve_rows)."""
import os
import re
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

torch = pytest.importorskip("torch")
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "search"), str(ROOT / "src")]


def _gpu():
    if not (ROOT / "bin/libimplicit_rows.so").exists():
        return False
    return subprocess.run([sys.executable, "-c", "import torch; torch.zeros(1).cuda()"], capture_output=True).returncode == 0      # another process may hold it


def test_sub_edges():
    """The rows picked keep their vertices, letters and targets; vertices without rows come last."""
    import strip_fast_lp as FL
    g = np.random.default_rng(0)
    deg = g.integers(1, 6, 200)
    first = np.concatenate([[0], np.cumsum(deg)])
    ed = dict(key=np.sort(g.choice(10**6, 200, replace=False)).astype(np.uint64), deg=deg.astype(np.uint8), c=g.integers(0, 64, first[-1]).astype(np.uint8), dst=g.integers(0, 200, first[-1]).astype(np.int32))
    e = np.sort(g.choice(first[-1], 90, replace=False))
    s, ids = FL.sub_edges(ed, first, e)
    n = int((s["deg"] > 0).sum())
    assert (s["deg"][:n] > 0).all() and (s["deg"][n:] == 0).all() and s["deg"].sum() == len(e) and len(np.unique(ids)) == len(ids)
    src = np.repeat(np.arange(len(ids)), s["deg"])
    assert (s["key"][src] == ed["key"][np.repeat(np.arange(200), deg)[e]]).all() and (np.diff(s["key"][:n].astype(np.int64)) > 0).all()
    assert (ids[s["dst"]] == ed["dst"][e]).all() and (s["c"] == ed["c"][e]).all()


@pytest.mark.parametrize("nt", [0, 7])
def test_edge_operator(nt):
    """The operator of 21 bytes a row (31 with the coupling in time) is the sparse matrix: products, scalings, and the solution of a small centre LP."""
    import scipy.sparse as sp
    import strip_fast_exact as X
    from gol_density import pdhg
    g = np.random.default_rng(1)
    n, nh, nphi, nf, nw = 1200, 100, 40, 11, 40
    src, dst, p1, p2, w = (g.integers(0, k, n) for k in (nh, nh, nphi, nphi, nw))
    dst[:50], p2[:80] = src[:50], p1[:80]                    # cancelling and doubled entries
    s1, s2 = g.choice([-1, 0, 1], n), g.choice([-1, 0, 1], n)
    M = sp.random(nw, nf, 0.2, random_state=1, data_rvs=lambda k: g.choice([-2, -1, 1], k)).tocsr()
    i, one = np.arange(n), np.ones(n)
    A = sp.coo_matrix((np.concatenate([one, -one, s1, s2]), (np.tile(i, 4), np.concatenate([dst, src, nh + p1, nh + p2]))), shape=(n, nh + nphi)).tocsr()
    A = sp.hstack([A, M[w]]).tocsr()
    time = None
    if nt:
        ti, tj = g.integers(0, nt, n), g.integers(0, nt, n)
        t1 = ((ti != tj) & (g.random(n) < 0.8)).astype(int)
        time = (ti, tj, t1, nt)
        A = sp.hstack([A, sp.coo_matrix((np.concatenate([t1, -t1]), (np.tile(i, 2), np.concatenate([ti, tj]))), shape=(n, nt))]).tocsr()
    A.eliminate_zeros()
    b = A @ g.normal(size=A.shape[1]) + g.exponential(1, n) * (g.random(n) < 0.7)
    e = X.EdgeOperator(src, dst, p1, s1, p2, s2, w, M, b, nh, nphi, device="cpu", time=time)
    o = pdhg.SparseOperator(A, b, np.zeros(A.shape[1]), device="cpu")
    for k in (e, o):
        k.precondition(10)
    assert np.allclose(e.dr[0], o.dr[0], rtol=1e-12) and np.allclose(e.dc, o.dc, rtol=1e-12)
    y, mu = torch.as_tensor(g.normal(size=A.shape[1])), torch.as_tensor(g.normal(size=n))
    assert np.allclose(e.As(y)[0], o.As(y)[0], atol=1e-12) and np.allclose(e.ATs([mu]), o.ATs([mu]), atol=1e-12)
    r = []
    for k in (e, o):
        k.reset_scaling()
        k.row_eps = 0.1
        r.append(pdhg.solve_operator(k, tol=1e-5, max_iter=6000, log=lambda m: None))
    assert abs(r[0].primal_obj - r[1].primal_obj) < 1e-3 * (1 + abs(r[1].primal_obj))


CLOSED = [os.environ.get(k) for k in ("CLOSED_CLASSES", "SKEL_TABLE", "EDGES", "WARM")]
needs = pytest.mark.skipif(not all(CLOSED) or not _gpu(), reason="needs a free GPU, bin/libimplicit_rows.so, and CLOSED_CLASSES, SKEL_TABLE, EDGES, WARM: a round of a split loop with value 0 (round 38 of gl-X47-letters)")


def _run(args, **env):
    env = dict(os.environ, BASE_CLASSES=CLOSED[0], SKEL_CLASSES=str(ROOT / "hpc/units/data/Gplus_135_classes.json"), FORBID="4", **env)
    r = subprocess.run([sys.executable, *args], cwd=ROOT, env=env, capture_output=True, text=True)
    return r.stdout + r.stderr[-3000:]


@needs
@pytest.mark.parametrize("away", ["0", "1"])
def test_certificate_of_a_closed_round(tmp_path, away):
    out = _run(["search/strip_fast_exact.py", str(tmp_path / "x")], OFFLOAD=away)
    assert "EXACT eta = 0" in out and ("the table is not" in out) == (away == "1"), out[-3000:]
    if away == "1":                                          # cut off after phase 2: the next run goes on from its saved state
        out = _run(["search/strip_fast_exact.py", str(tmp_path / "x")])
        assert "phase 2 goes on from iteration" in out and "EXACT eta = 0" in out, out[-3000:]


@needs
@pytest.mark.parametrize("theta", ["0", "0.05"])
def test_rows_left_out(tmp_path, theta):
    """The LP on the nearly tight rows alone (ROWGEN) ends at the value of the LP on all rows, with no row outside violated by more than those inside."""
    out = _run(["search/strip_implicit_lp.py", "1"], WARM_EDGES=CLOSED[2], FAST="1", ROWGEN=theta, WARM=CLOSED[3] + ":1", TOL="5e-6", MAXIT="60000", OMEGA0="1e-3", OMEGA_MIN="1e-5")
    m = re.search(r"eta = (\S+) \(dual (\S+), kkt (\S+) after", out)
    assert m, out[-3000:]
    assert abs(float(m[1])) < 2e-5 and abs(float(m[2])) < 2e-5 and float(m[3]) < 5e-5, out[-3000:]
    if theta != "0":
        n, N = map(int, re.findall(r"rows: slack < \S+: (\d+) of (\d+) in the LP", out)[-1])
        assert n < N / 2
        inside, whole = map(float, re.findall(r"worst violation (\S+) inside, (\S+) on all rows", out)[-1])
        assert whole <= max(1.0001 * inside, 1e-7)


@needs
def test_rows_left_out_from_a_bad_start(tmp_path):
    """From a point that violates more rows than there is room for, the choice of rows ends and the solve goes on (it hung on 2026-12-27)."""
    z = np.load(CLOSED[3])
    d = {k: z[k] for k in z.files}
    d["h"] = (np.random.default_rng(0).normal(size=d["h"].shape) * 0.5).astype(np.float32)
    np.savez(tmp_path / "bad.npz", **d)
    out = _run(["search/strip_implicit_lp.py", "1"], WARM_EDGES=CLOSED[2], FAST="1", ROWGEN="0.05", ROWGEN_CAP="2.2e6", WARM=f"{tmp_path}/bad.npz:1", TOL="1e-5", MAXIT="6000", OMEGA0="1e-3", OMEGA_MIN="1e-5")
    assert "more violated rows than the card holds" in out and re.search(r"eta = \S+ \(dual", out), out[-3000:]

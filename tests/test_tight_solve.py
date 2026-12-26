"""csrc/tight_solve.cpp: exact solutions of sparse integer systems over a power of 2, close to the given floating point; contradictions are found."""
import subprocess
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
pytestmark = pytest.mark.ctools


@pytest.fixture(scope="module")
def exe(tmp_path_factory):
    out = tmp_path_factory.mktemp("bin") / "tight_solve"
    subprocess.run(["g++", "-O2", "-std=c++17", "-o", str(out), str(ROOT / "csrc/tight_solve.cpp")], check=True)
    return out


def _run(exe, tmp, A, b, cls, x, lq=26):
    m, n = A.shape
    i, j = np.nonzero(A)
    with open(tmp / "in", "wb") as f:
        np.array([m, n, len(i), lq], dtype=np.int64).tofile(f)
        np.concatenate([[0], np.cumsum((A != 0).sum(axis=1))]).astype(np.int64).tofile(f)
        j.astype(np.int32).tofile(f), A[i, j].astype(np.int64).tofile(f), b.astype(np.int64).tofile(f), cls.astype(np.uint8).tofile(f), x.astype(np.float64).tofile(f)
    r = subprocess.run([str(exe), str(tmp / "in"), str(tmp / "out")], capture_output=True, text=True)
    if r.returncode:
        return r, None, None
    z = np.fromfile(tmp / "out", dtype=np.int64)
    return r, int(z[0]), z[1:]


@pytest.mark.parametrize("seed", range(8))
def test_cycle_systems(exe, tmp_path, seed):
    """Rows h(t) - h(s) + phi(a) - phi(b) + window terms = rhs, from a known solution, as in a certificate."""
    g = np.random.default_rng(seed)
    nh, np_, nf, m = 40, 25, 6, 150
    A = np.zeros((m, nh + np_ + nf), dtype=np.int64)
    r = np.arange(m)
    for lo, k, s in ((0, nh, 1), (0, nh, -1), (nh, np_, 1), (nh, np_, -1)):
        np.add.at(A, (r, lo + g.integers(0, k, m)), s)
    np.add.at(A, (r, nh + np_ + g.integers(0, nf, m)), g.choice([1, -1, -2], m))
    x0 = np.r_[g.integers(-20, 20, nh + np_), g.integers(-5, 5, nf)]
    b = A @ x0
    # a floating solution near x0: x0 plus a kernel vector plus noise
    _, s, V = np.linalg.svd(A.astype(float))
    N = V[(s > 1e-9).sum():]
    x = x0 + N.T @ g.normal(size=len(N)) + 1e-10 * g.normal(size=len(x0))
    res, l, num = _run(exe, tmp_path, A, b, np.repeat([0, 1, 2], [nh, np_, nf]), x)
    assert l is not None, res.stdout
    assert (A @ num == b * 2 ** l).all() and np.abs(num / 2.0 ** l - x).max() < 1e-4
    assert f"rank {np.linalg.matrix_rank(A)} " in res.stdout
    bad = b.copy()
    bad[g.integers(m)] += 1                                         # more rows than rank: almost surely a contradiction, else still a solution
    res, l, num = _run(exe, tmp_path, A, bad, np.repeat([0, 1, 2], [nh, np_, nf]), x)
    assert ("INCONSISTENT" in res.stdout) if l is None else (A @ num == bad * 2 ** l).all()

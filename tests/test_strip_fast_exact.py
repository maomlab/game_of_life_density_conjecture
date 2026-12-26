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


CLOSED = [os.environ.get(k) for k in ("CLOSED_CLASSES", "SKEL_TABLE", "EDGES", "WARM")]
needs = pytest.mark.skipif(not all(CLOSED) or not _gpu(), reason="needs a free GPU, bin/libimplicit_rows.so, and CLOSED_CLASSES, SKEL_TABLE, EDGES, WARM: a round of a split loop with value 0 (round 38 of gl-X47-letters)")


def _run(args, **env):
    env = dict(os.environ, BASE_CLASSES=CLOSED[0], SKEL_CLASSES=str(ROOT / "hpc/units/data/Gplus_135_classes.json"), FORBID="4", **env)
    r = subprocess.run([sys.executable, *args], cwd=ROOT, env=env, capture_output=True, text=True)
    return r.stdout + r.stderr[-3000:]


@needs
def test_certificate_of_a_closed_round(tmp_path):
    assert "EXACT eta = 0" in _run(["search/strip_fast_exact.py", str(tmp_path / "x")])


@needs
@pytest.mark.parametrize("theta", ["0", "0.05"])
def test_rows_left_out(tmp_path, theta):
    """The LP on the nearly tight rows alone (ROWGEN) ends at the value of the LP on all rows, with no row outside violated by more than those inside."""
    out = _run(["search/strip_implicit_lp.py", "1"], FAST="1", ROWGEN=theta, WARM=CLOSED[3] + ":1", TOL="5e-6", MAXIT="60000", OMEGA0="1e-3", OMEGA_MIN="1e-5")
    m = re.search(r"eta = (\S+) \(dual (\S+), kkt (\S+) after", out)
    assert m, out[-3000:]
    assert abs(float(m[1])) < 2e-5 and abs(float(m[2])) < 2e-5 and float(m[3]) < 5e-5, out[-3000:]
    if theta != "0":
        n, N = map(int, re.findall(r"rows: (\d+) of (\d+) in the LP", out)[-1])
        assert n < N / 2
        inside, whole = map(float, re.findall(r"worst violation (\S+) inside, (\S+) on all rows", out)[-1])
        assert whole <= max(1.0001 * inside, 1e-7)

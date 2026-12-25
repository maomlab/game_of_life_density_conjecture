"""Starting points of search/strip_implicit_lp.py from another window set: fewer windows (restriction) and more (WARM_GROW).
A starting point must not change the value that the solve converges to."""
import os
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("torch")
ROOT = Path(__file__).resolve().parents[1]
pytestmark = pytest.mark.ctools


def _solve(tmp, name, classes, **env):
    out = tmp / f"{name}.npz"
    e = {k: v for k, v in os.environ.items() if not k.startswith(("WARM", "SKEL", "CKPT", "OMEGA"))}
    e.update(BASE_CLASSES=str(ROOT / "hpc/units/data" / classes), SKEL_CLASSES=str(ROOT / "hpc/units/data/S69_classes.json"),
             SKEL_TABLE=str(tmp / "table.npz"), EDGES=str(tmp / f"{name}_edges"), TOL="3e-5", MAXIT="15000", DTYPE="f8", LOG2CAP="22", OMEGA0="1e-3", OMEGA_MIN="1e-4", SAVE=str(out), CUDA_VISIBLE_DEVICES="", **env)
    r = subprocess.run([sys.executable, str(ROOT / "search/strip_implicit_lp.py"), "1"], env=e, cwd=ROOT, capture_output=True, text=True)
    assert r.returncode == 0, r.stdout[-1500:] + r.stderr[-1500:]
    return float(np.load(out)["eta"]), r.stdout


@pytest.fixture(scope="module")
def tmp(tmp_path_factory):
    """A directory with one automaton for both window sets: the depth-1 skeleton of G+ x D_4."""
    d = tmp_path_factory.mktemp("warm")
    code = ("import sys, numpy as np; sys.path[:0] = ['src', 'search']; import strip_implicit_lp as L; "
            "t = L.skeleton(L.read_classes('hpc/units/data/Gplus_135_classes.json'), 1); np.savez(sys.argv[1], tab=t, old=np.arange(len(t)))")
    e = dict(os.environ, SKEL_CLASSES=str(ROOT / "hpc/units/data/Gplus_135_classes.json"), FORBID="4")
    e.pop("SKEL_TABLE", None)
    subprocess.run([sys.executable, "-c", code, str(d / "table.npz")], env=e, cwd=ROOT, check=True, capture_output=True)
    return d


def test_points_of_smaller_and_larger_window_sets_are_good_starts(tmp):
    small, _ = _solve(tmp, "small", "S69_classes.json")
    large, _ = _solve(tmp, "large", "Gplus_135_classes.json")
    assert small <= large + 1e-4                               # fewer windows, smaller value
    start = lambda name: dict(WARM=f"{tmp}/{name}.npz:1", WARM_EDGES=f"{tmp}/{name}_edges")   # noqa: E731
    up, log = _solve(tmp, "up", "Gplus_135_classes.json", WARM_GROW="1", **start("small"))
    assert "WARM_GROW" in log and abs(up - large) < 2e-4
    down, log = _solve(tmp, "down", "S69_classes.json", **start("large"))
    assert " 0 of" in log and abs(down - small) < 2e-4
    with pytest.raises(AssertionError, match="does not cover all windows"):
        _solve(tmp, "no", "Gplus_135_classes.json", **start("small"))

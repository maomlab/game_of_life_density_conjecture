"""The lean CUDA sweep (search/strip_fast_lp.py, FAST=1) does the same iteration as the PyTorch operator: same values, same multipliers.  Needs a free GPU."""
import os
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

torch = pytest.importorskip("torch")
ROOT = Path(__file__).resolve().parents[1]
pytestmark = pytest.mark.ctools


def _gpu():
    if not (ROOT / "bin/libimplicit_rows.so").exists():
        return False
    r = subprocess.run([sys.executable, "-c", "import torch; torch.zeros(1).cuda()"], capture_output=True)      # another process may hold it
    return r.returncode == 0


def _solve(tmp, name, classes, **env):
    out = tmp / f"{name}.npz"
    e = {k: v for k, v in os.environ.items() if not k.startswith(("WARM", "SKEL", "CKPT", "OMEGA", "FAST"))}
    e.update(BASE_CLASSES=str(ROOT / "hpc/units/data" / classes), SKEL_CLASSES=str(ROOT / "hpc/units/data/S69_classes.json"),
             SKEL_TABLE=str(tmp / "table.npz"), EDGES=str(tmp / f"{classes}_edges"), TOL="1e-12", MAXIT="640", DTYPE="f8", LOG2CAP="22", OMEGA0="1e-3", OMEGA_MIN="1e-4",
             SAVE=str(out), CKPT=str(tmp / f"{name}_ck.npz"), **env)
    r = subprocess.run([sys.executable, str(ROOT / "search/strip_implicit_lp.py"), "1"], env=e, cwd=ROOT, capture_output=True, text=True)
    assert r.returncode == 0, r.stdout[-1500:] + r.stderr[-1500:]
    return np.load(out), np.load(tmp / f"{name}_ck.npz"), r.stdout


@pytest.fixture(scope="module")
def tmp(tmp_path_factory):
    if not _gpu():
        pytest.skip("no free GPU or no bin/libimplicit_rows.so (hpc/tools/build_cuda.sh)")
    d = tmp_path_factory.mktemp("fast")
    code = ("import sys, numpy as np; sys.path[:0] = ['src', 'search']; import strip_implicit_lp as L; "
            "t = L.skeleton(L.read_classes('hpc/units/data/Gplus_135_classes.json'), 1); np.savez(sys.argv[1], tab=t, old=np.arange(len(t)))")
    e = dict(os.environ, SKEL_CLASSES=str(ROOT / "hpc/units/data/Gplus_135_classes.json"), FORBID="4")
    e.pop("SKEL_TABLE", None)
    subprocess.run([sys.executable, "-c", code, str(d / "table.npz")], env=e, cwd=ROOT, check=True, capture_output=True)
    return d


def _same(a, b):
    (za, ca, _), (zb, cb, _) = a, b
    for q in ("eta", "dual", "slack"):
        assert abs(float(za[q]) - float(zb[q])) < 1e-6 * max(1, abs(float(za[q])))
    assert int(ca["iterations"]) == int(cb["iterations"]) and abs(float(ca["omega"]) / float(cb["omega"]) - 1) < 1e-4
    assert np.abs(ca["mu"] - cb["mu"]).sum() < 1e-4 * np.abs(ca["mu"]).sum()
    assert np.abs(za["mass"] - zb["mass"]).max() < 1e-6 and np.abs(za["phi"] - zb["phi"]).max() < 1e-4 and np.abs(za["f"] - zb["f"]).max() < 1e-4


def test_cold_start_restarts_and_larger_window_set(tmp):
    old, new = _solve(tmp, "old", "S69_classes.json"), _solve(tmp, "new", "S69_classes.json", FAST="1")
    _same(old, new)
    assert "restarts 0" not in new[2].splitlines()[-3]
    w = dict(WARM=f"{tmp}/old.npz:1", WARM_EDGES=f"{tmp}/S69_classes.json_edges", WARM_GROW="3")
    _same(_solve(tmp, "old2", "Gplus_135_classes.json", **w), _solve(tmp, "new2", "Gplus_135_classes.json", FAST="1", **w))

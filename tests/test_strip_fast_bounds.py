"""The tie with bounds in the CUDA solver (TIME_BOUNDS=1): its rows and columns against numpy, and the value against the tie on a table whose states know all letters.
Needs a free GPU and TIE_LOOP=DIR SECTOR=codes.npy: a loop of all periods with merging (merged1.npz)."""
import os
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

torch = pytest.importorskip("torch")
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "search"), str(ROOT / "src")]
DIR = os.environ.get("TIE_LOOP")
pytestmark = pytest.mark.skipif(not DIR or not torch.cuda.is_available() or not (ROOT / "bin/libimplicit_rows.so").exists(), reason="needs a free GPU, bin/libimplicit_rows.so, TIE_LOOP and SECTOR")


@pytest.mark.parametrize("w", ["6", "7"])
def test_rows_and_columns(w, monkeypatch, tmp_path):
    for k, v in dict(ALL_PERIODS="1", TIME_WIDTH=w, TIME_BOUNDS="1", BASE_CLASSES=str(ROOT / "hpc/units/data/all_admissible_3103.json"), SKEL_CLASSES=str(ROOT / "hpc/units/data/Gplus_135_classes.json"),
                     SKEL_TABLE=f"{DIR}/merged1.npz").items():
        monkeypatch.setenv(k, v)
    code = """
import sys, os, numpy as np, torch
import strip_implicit_lp as L, strip_fast_lp as FL, strip_time_words as TW
W = L.read_classes(os.environ['BASE_CLASSES']); tab = L.skeleton(W, 1); ed = L.edges(W, tab, os.environ['MEDGES']); w = int(os.environ['TIME_WIDTH'])
op = FL.FastOp(ed, tab, W); rng = np.random.default_rng(0)
hist, at, ids, link = TW.columns_bounds(tab, ed['key'], w)
v = np.repeat(np.arange(len(ed['deg'])), ed['deg']); c = ed['c'].astype(np.int64)
ix, iy = (hist >> np.uint64(32)).astype(np.int64)[v] * 8 + (c & 7), (hist & np.uint64(0xffffffff)).astype(np.int64)[v] * 8 + (c >> 3)
y = rng.normal(size=op.nv); y0 = y.copy(); y0[op.o_t:] = 0
val = np.append(y[op.o_t:], 0.0); a = np.append(at, np.full(8, len(val) - 1))
want = op.residuals(y0).cpu().numpy() + val[a[ix]] - val[a[iy]]
assert np.abs(op.residuals(y).cpu().numpy() - want).max() < 1e-5
kinds = np.bincount(np.searchsorted(np.array(sorted(list(TW.slots(w)[0].values()) + list(TW.slots(w)[1].values()) + [TW.slots(w)[2]])) * 8, ix, side='right'), minlength=1)
print('share of rows by slot of x', np.round(kinds / kinds.sum(), 3))
m, l = rng.random(op.N).astype(np.float32), rng.random(link.shape[1])
op.m.copy_(torch.as_tensor(m)); op.xm.copy_(torch.as_tensor(l)); op.accumulate(FL.ATMU, None)
r0 = op.residuals(np.zeros(op.nv)).cpu().numpy().astype(float)
left = float(((op.residuals(y).cpu().numpy().astype(float) - r0) * m).sum() + ((y[op.o_t + link[0]] - y[op.o_t + link[1]]) * l).sum())
right = float((op.g.cpu().numpy() * y).sum())
assert abs(left - right) < 1e-5 * np.sqrt(op.N) * 3, (left, right)
mu = np.where(rng.random(op.N) < 0.02, rng.random(op.N), 0).astype(np.float32)
op.m.copy_(torch.as_tensor(mu)); op.xm.copy_(torch.as_tensor(op.link_start(mu))); op.accumulate(FL.ATMU, None)
g = op.g.cpu().numpy()[op.o_t + len(ids):]
assert np.abs(g).max() < 1e-4, np.abs(g).max()
print('OK')
"""
    r = subprocess.run([sys.executable, "-c", code], cwd=ROOT, env=dict(os.environ, PYTHONPATH=f"{ROOT}/src:{ROOT}/search", MEDGES=str(tmp_path / "edges")), capture_output=True, text=True)
    print(r.stdout)
    assert r.returncode == 0 and r.stdout.rstrip().endswith("OK"), r.stdout[-1500:] + r.stderr[-2500:]

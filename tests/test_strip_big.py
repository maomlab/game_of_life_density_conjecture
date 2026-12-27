"""The solver whose rows stay in the computer's memory (search/strip_big_lp.py) against the one that keeps them on the card.
Needs a free GPU and BIG_DIR with split.npz, edges.*, cert.npz, ckpt.npz of a solved table of all periods (TIME_WIDTH, SECTOR as it was solved), e.g. a seed of hpc/tools/timeloop2.sh."""
import os
import sys
from pathlib import Path

import numpy as np
import pytest

torch = pytest.importorskip("torch")
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "search"), str(ROOT / "src")]
DIR = os.environ.get("BIG_DIR")
pytestmark = pytest.mark.skipif(not DIR or not torch.cuda.is_available() or not (ROOT / "bin/libimplicit_rows.so").exists(), reason="needs a free GPU, bin/libimplicit_rows.so and BIG_DIR")


@pytest.fixture(scope="module")
def both():
    os.environ.update(ALL_PERIODS="1", BASE_CLASSES=str(ROOT / "hpc/units/data/all_admissible_3103.json"), SKEL_CLASSES=str(ROOT / "hpc/units/data/Gplus_135_classes.json"), SKEL_TABLE=f"{DIR}/split.npz", WARM_EDGES=f"{DIR}/edges", BIG_CHUNK=str(1 << 16))
    import strip_big_lp as B
    import strip_fast_lp as FL
    import strip_implicit_lp as L
    W = L.read_classes(os.environ["BASE_CLASSES"])
    tab = L.skeleton(W, 1)
    ed = L.edges(W, tab, f"{DIR}/edges", mapped=True)
    full = {k: np.array(v) for k, v in ed.items()}
    assert len(ed["c"]) > 4 * B.CHUNK
    y0 = L.lift(FL.FastOp(full, tab, W), full["key"], tab, L.pruned(tab)[1], tab, W, f"{DIR}/cert.npz", 1)
    return B, FL, W, tab, ed, full, y0


def test_sweeps(both):
    B, FL, W, tab, ed, full, y0 = both
    a, b = FL.FastOp(full, tab, W), B.BigOp(ed, tab, W)
    assert (a.nv, a.np_, a.nt, a.N) == (b.nv, b.np_, b.nt, b.N) and (a.full[0] == b.full[0]).all()
    y = y0 + np.random.default_rng(0).normal(size=len(y0)) * 0.01
    r = a.residuals(y).cpu().numpy()
    got = np.concatenate([p[6].cpu().numpy() for p in b.residual_pieces(y)])
    assert np.array_equal(r, got)
    va, vb = a.viol(y), b.viol(y)
    assert abs(va[0] - vb[0]) < 1e-9 * va[0] and va[1] == vb[1]
    mu = np.random.default_rng(1).random(a.N).astype(np.float32)
    assert np.allclose(a.window_mass(mu).cpu(), b.window_mass(mu).cpu(), rtol=1e-6) and np.allclose(a.gP.cpu(), b.gP.cpu(), rtol=1e-6)
    assert np.allclose(a.grow(y, 20, 0.01), b.grow(y, 20, 0.01), atol=1e-5)


def test_choice_and_sub_table(both):
    B, FL, W, tab, ed, full, y0 = both
    b = B.BigOp(ed, tab, W)
    first = np.concatenate([[0], np.cumsum(full["deg"], dtype=np.int64)])
    y = y0 + np.random.default_rng(0).normal(size=len(y0)) * 0.01
    r = np.concatenate([p[6].cpu().numpy() for p in b.residual_pieces(y)])
    keep = np.random.default_rng(2).random(b.N) < 0.01
    for room in (b.N, int(0.3 * b.N), int((r > 0).sum() * 0.5)):
        pick, th = B.choose(b, y, 0.05, lambda i, j, r: torch.from_numpy(keep[i:j]).cuda(), lambda n: room, b.N)
        assert np.array_equal(pick, keep | (r > np.float32(-th))) and (r > -th).sum() <= room
        assert (r > -th * (0.6 if th > 0 else 1.2)).sum() > 0
    sub, ids = B.sub_table(b, pick)
    want, idw = FL.sub_edges(full, first, np.flatnonzero(pick))
    assert np.array_equal(ids, idw) and all(np.array_equal(sub[k], want[k]) for k in want)


def test_solve(both, monkeypatch):
    B, FL, W, tab, ed, full, y0 = both
    monkeypatch.setenv("ROWGEN_CAP", str(int(0.6 * len(full["c"]))))
    z = np.load(f"{DIR}/ckpt.npz")
    kw = dict(tol=2e-5, max_iter=60000, y0=y0, mu0=z["mu"], omega0=float(z["omega"]), omega_min=3e-5, log=lambda m: print(m, flush=True), log_every=5)
    want = FL.solve(FL.FastOp(full, tab, W), **kw)
    b = B.BigOp(ed, tab, W)
    got = B.solve_big(b, ed, tab, W, 0.05, **kw)
    print(want.primal_obj, want.dual_obj, want.kkt, got.primal_obj, got.dual_obj, got.kkt)
    assert got.kkt < 5e-5 and abs(got.primal_obj - want.primal_obj) < 1e-4 and abs(got.dual_obj - want.dual_obj) < 1e-4


@pytest.mark.parametrize("share", [0.6, 0.35])
def test_solve_from_a_bad_start(both, monkeypatch, share):
    """From 0 most rows are violated and more want to join than fit: the choice of rows must settle, not swing."""
    B, FL, W, tab, ed, full, y0 = both
    monkeypatch.setenv("ROWGEN_CAP", str(int(share * len(full["c"]))))
    want = float(np.load(f"{DIR}/cert.npz")["eta"])
    lines = []
    b = B.BigOp(ed, tab, W)
    try:
        got = B.solve_big(b, ed, tab, W, 0.05, tol=5e-5, max_iter=150000, y0=np.zeros(b.nv), omega_min=3e-5, log=lambda m: lines.append(m), log_every=20)
    finally:
        print("\n".join(x for x in lines if "rows:" in x)[-6000:])
    print(want, got.primal_obj, got.dual_obj, got.kkt, got.iterations)
    assert got.kkt < 3e-4 and abs(got.primal_obj - want) < 1e-3 and abs(got.dual_obj - want) < 1e-3

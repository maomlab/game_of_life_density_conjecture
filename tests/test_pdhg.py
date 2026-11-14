"""The matrix-free PDHG solver: operator, shards and agreement with HiGHS."""
import numpy as np
import pytest

torch = pytest.importorskip("torch")

from gol_density import pdhg  # noqa: E402
from gol_density.thin import lp as L  # noqa: E402
from gol_density.thin import solve as S  # noqa: E402

pytestmark = pytest.mark.gpu


@pytest.mark.parametrize("rot", [True, False])
@pytest.mark.parametrize("shards", [1, 3])
def test_operator_matches_the_matrix(a2_triples, rot, shards):
    lp = L.build_lp(3, 5, a2_triples, rot=rot)
    A = lp.matrix()
    op = pdhg.ThinOperator(lp, ["cpu"], torch.float64, shard_rows=-(-lp.N // shards))
    assert len(op.shards) == shards
    rng = np.random.default_rng(0)
    y, mu = rng.standard_normal(lp.nv), rng.random(lp.N)
    ay = np.concatenate([t.numpy() for t in op.A(torch.as_tensor(y))])
    at = op.AT([torch.as_tensor(mu[sh["a"]:sh["b"]]) for sh in op.shards]).numpy()
    assert np.allclose(ay, A @ y) and np.allclose(at, A.T @ mu)


def test_preconditioner_stays_finite(a2_triples):
    lp = L.build_lp(3, 5, a2_triples, rot=True)
    op = pdhg.ThinOperator(lp, ["cpu"], torch.float64)
    op.precondition()
    assert torch.isfinite(op.dc).all() and float(op.dc.max()) < 1e3
    assert all(torch.isfinite(d).all() for d in op.dr)


@pytest.mark.parametrize("k,shards", [(4, 1), (5, 2)])
def test_agrees_with_highs(a2_triples, k, shards):
    lp = L.build_lp(3, k, a2_triples, rot=True)
    ref = S.solve_highs(lp)
    sol = pdhg.solve_thin(lp, tol=1e-7, devices="cpu", shard_rows=-(-lp.N // shards))
    assert sol.status == "Converged"
    assert abs(sol.value - ref.value) < 2e-6
    # the verified bound is a true upper bound and close to the optimum
    assert sol.bound >= ref.value - 1e-9 and sol.bound - ref.value < 1e-5
    assert abs(sol.mu.sum() - 1) < 1e-9

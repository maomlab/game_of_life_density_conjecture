"""search/tie_real.py: the sums by class are the means of tests/test_tie_anneal.py; the LP finds the tie that telescopes away a known gain, and an obstruction where there is one."""
import os
import sys

import numpy as np
import pytest

sys.path[:0] = [os.path.dirname(os.path.abspath(__file__)), os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'search')]
pytest.importorskip('scipy')
import tie_real as TR                 # noqa: E402
from test_tie_anneal import life, mean           # noqa: E402


def test_rows_and_solve():
    rng, cls = np.random.default_rng(1), TR.classes()
    th = (0.1 * rng.standard_normal(1 << 18))[cls]
    X = (rng.random((40, 9, 11)) < 0.45).astype(np.int8)
    assert all(np.array_equal(TR.life(X)[i], life(X[i])) for i in range(40))
    c, D = TR.rows(X, cls)
    assert np.allclose((c + D @ th) / 99, [mean(x.astype(int), th) for x in X])
    O = TR.orbits(X[:3], 50)                                 # whole orbits: distinct patterns, closed under a step while there is room
    assert len({x.tobytes() for x in O}) == len(O)
    # a cycle of density 1/2 or less never obstructs: its rows sum to a multiple of the density
    v, t, w, _ = TR.solve(c / 99, D / 99, np.zeros(1 << 18), 5.0)
    assert (c / 99 + D @ t / 99).max() <= v + 2e-6 and abs(w.sum() - 1) < 1e-6
    assert abs((w * c / 99).sum() - v) < 1e-6 or np.abs(t).max() > 4.99      # the weights prove v unless the box holds
    # two rows whose window statistics cancel and whose gains do not: no tie can help
    import scipy.sparse as sp
    M = sp.csr_matrix((np.array([1.0, -1.0, -1.0, 1.0]), ([0, 0, 1, 1], [5, 9, 5, 9])), shape=(2, 1 << 18))
    v, _, w, _ = TR.solve(np.array([0.3, -0.1]), M, np.zeros(1 << 18), 5.0)
    assert abs(v - 0.1) < 1e-7 and np.allclose(w, 0.5)

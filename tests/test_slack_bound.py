"""The choice of rows of the solver on the nearly tight rows (search/strip_fast_lp.py, slack_bound) ends whatever the point is."""
import os
import sys

import numpy as np
import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "search"))
FL = pytest.importorskip("strip_fast_lp")


@pytest.mark.parametrize("shift", [-1.0, -0.02, 0.0, 0.5, 80.0])
def test_slack_bound_takes_at_most_the_room(shift):
    r = np.random.default_rng(1).normal(size=20000).astype(np.float32) * 0.3 + shift      # residuals: > 0 violated
    for room in (0, 1, 500, 10000, 20000):
        th = FL.slack_bound(lambda t: int((r > t).sum()), 0.05, room, float(r.max()))
        n = int((r > -th).sum())
        assert n <= room and th <= 0.05
        if th < 0:                                            # only when the violated rows alone are too many, and then nearly all the room is used
            assert int((r > 0).sum()) > room and n >= room - 1
        if room == 20000:
            assert th == 0.05

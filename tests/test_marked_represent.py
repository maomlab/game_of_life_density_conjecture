"""Representative states between two marked tables (search/marked_represent.py), where the right answer is known: the new table is the old one with a parity of the steps as more memory."""
import os
import sys

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]
from test_marked_strips import problem   # noqa: E402, F401


def test_representative_is_the_state_without_the_parity(problem):   # noqa: F811
    import marked_represent as MR
    A = {k: np.asarray(v) for k, v in problem[2]['drop'][0].items()}      # the tables of the loop and the closed one are of this sort: every state has a kind
    K, t = len(A['tab']), A['tab'].astype(np.int64)
    B = dict(A, **{f: np.concatenate([A[f], A[f]]) for f in ('kind', 'last')})
    B['tab'] = np.concatenate([np.where(t >= 0, t + K, -1), t]).astype(np.int32)      # state + K * parity
    rng = np.random.default_rng(5)
    mass = np.where(t >= 0, rng.random(t.shape) + 0.05, 0.0)
    W = MR.words(A, mass, 3000, 160, rng)
    cd, ct = MR.together(A, B, W, burn=40)
    assert ct.sum() > 1e5 and (cd // K % K == cd % K).all()          # the two runs are always at the same state of the old table
    rep = MR.represent(A, B, cd, ct, mass)
    seen = np.unique(cd // K)
    assert len(seen) > K / 4 and np.array_equal(rep[seen], seen % K)
    assert (A['kind'][rep] == B['kind']).all() and (A['last'][rep] == B['last']).all()

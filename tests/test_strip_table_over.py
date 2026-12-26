"""strip_bf_implicit.table_over: the independent checker's test that a table rejects exactly what D_w x the forbidden words rejects."""
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "search"), str(ROOT / "src")]


@pytest.fixture(scope="module")
def tables():
    import strip_bf_implicit as B
    from gol_density import strips as S
    from strip_forbid import forbid_factor
    from strip_mirror import with_letters
    F0 = np.asarray(S.skeleton_table(forbid_factor(4))).astype(np.int64)
    F = B.with_word_list(F0, str(ROOT / "results/strip-X47-letters-exact/words_split.npz"))
    T = with_letters(F, 2)
    return B, F0, F, np.asarray(T[0] if isinstance(T, tuple) else T).astype(np.int64)


def test_a_refinement_is_accepted(tables):
    B, _, F, T = tables
    over, n = B.table_over(T, F)
    ok = T >= 0
    seen = over >= 0
    assert n == seen.sum() > len(F) // 2 and (over[T[seen][ok[seen]]] == F[over[seen]][ok[seen]]).all()


def test_wrong_tables_are_refused(tables):
    B, F0, F, T = tables
    with pytest.raises(AssertionError):
        B.table_over(T, F0)                                          # rejects words that D_4 alone allows
    live = np.flatnonzero((T >= 0).sum(axis=1) > 1)
    bad = T.copy()
    s = live[len(live) // 2]
    bad[s, np.flatnonzero(bad[s] >= 0)[0]] = -1                      # one more word rejected
    with pytest.raises(AssertionError):
        B.table_over(bad, F)
    bad = T.copy()
    s = next(x for x in live if (T[x] < 0).any())
    bad[s, np.flatnonzero(bad[s] < 0)[0]] = 0                        # a forbidden word allowed
    with pytest.raises(AssertionError):
        B.table_over(bad, F)

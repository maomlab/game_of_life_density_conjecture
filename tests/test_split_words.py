"""The small automaton under a table with chosen words (search/strip_table_split_words.py: reasons, fits)."""
import itertools
import os
import sys

import numpy as np

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, os.path.join(ROOT, 'search'))

import strip_table_split_words as M  # noqa: E402
from strip_table_genuine import ends  # noqa: E402
from strip_words_recheck import flip  # noqa: E402


def test_fits_is_the_rule_both_ways():
    g = np.random.default_rng(0)
    for _ in range(300):
        c = g.integers(0, 2, (2, 3, 3))                    # generation, row (outer first), column
        q = tuple(int(sum(c[t, 0, j] << (2 * t) | c[t, 1, j] << (2 * t + 1) for t in (0, 1))) for j in range(3))
        w = tuple(int(sum(c[t, 1, j] << (2 * t) | c[t, 2, j] << (2 * t + 1) for t in (0, 1))) for j in range(3))
        n = c.sum(axis=(1, 2)) - c[:, 1, 1]
        want = all(int(n[t] == 3 or (c[t, 1, 1] and n[t] == 2)) == c[1 - t, 1, 1] for t in (0, 1))
        assert M.fits(q, w) == want


def test_reasons_explain_every_row_above():
    z = np.load(os.path.join(ROOT, 'results', 'strip-all-letters-r9-exact', 'words.npz'))
    words = sorted({tuple(int(g) for g in v if g >= 0) for v in z['words']} - {()}, key=lambda v: (len(v), v))
    two = [v for w in words if len(w) <= 7 for v in [M.dead_side(w)] if v == w and M.rows_needed(v) == 2 and not ends(flip(w), 1)][:6]
    assert len(two) == 6
    for w in two:
        why = M.reasons(w)
        assert why and all(ends(r, 1) for r in why)
        seen = 0
        for a in itertools.product((0, 1, 4, 5), repeat=len(w)):       # every row above, without the shortcuts of reasons()
            q = tuple(((g & 5) << 1) | x for g, x in zip(w, a))
            if all(M.fits(q[j - 2:j + 1], w[j - 2:j + 1]) for j in range(2, len(w))):
                seen += 1
                assert any(q[i:i + len(r)] == r for r in why for i in range(len(q) - len(r) + 1))
        assert seen                                        # it does have one row above

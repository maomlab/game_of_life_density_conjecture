"""Row-pair words without a continuation (search/strip_words.py), against brute force."""
import itertools
import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "search"))
SW = pytest.importorskip("strip_words")


def _life(c, n):
    return int(n == 3 or (c and n == 2))


def _brute(word, k):
    """Is there any choice of k further rows for which the outer row and the first k - 1 new rows have period 2?"""
    n = len(word)
    known = [[[(g >> (1 + 2 * t)) & 1 for g in word], [(g >> (2 * t)) & 1 for g in word]] for t in (0, 1)]   # [t][inner, outer]
    for bits in itertools.product((0, 1), repeat=2 * k * n):
        x = [known[t] + [list(bits[(t * k + r) * n:(t * k + r + 1) * n]) for r in range(k)] for t in (0, 1)]
        if all(_life(x[t][r][j], sum(x[t][a][b] for a in (r - 1, r, r + 1) for b in (j - 1, j, j + 1)) - x[t][r][j]) == x[1 - t][r][j]
               for t in (0, 1) for r in range(1, k + 1) for j in range(1, n - 1)):
            return True
    return False


def test_extendable_agrees_with_brute_force_for_one_row():
    rng = np.random.default_rng(1)
    words = [tuple(w) for w in rng.integers(0, 16, (40, 5)).tolist()]
    got = [SW.extendable(w, 1) for w in words]
    assert got == [_brute(w, 1) for w in words]
    assert 0 < sum(got) < len(got)                     # both answers occur


def test_two_rows_forbid_more_than_one():
    rng = np.random.default_rng(2)
    words = [tuple(w) for w in rng.integers(0, 16, (300, 4)).tolist()]
    one, two = ([SW.extendable(w, k) for w in words] for k in (1, 2))
    assert all(a or not b for a, b in zip(one, two))   # two rows extend only what one row does
    for w in [w for w, a, b in zip(words, one, two) if a and not b][:2]:
        assert not _brute(w, 2)


def test_automaton_rejects_exactly_the_words_that_contain_a_listed_one():
    words = [(1, 2, 3), (2, 3, 4, 5), (3, 3)]
    go = SW.automaton(words)
    rng = np.random.default_rng(3)
    for w in rng.integers(0, 6, (2000, 7)).tolist():
        q = 0
        for g in w:
            q = go[q, g] if q >= 0 else -1
        assert (q < 0) == any(tuple(w[i:i + len(v)]) == v for v in words for i in range(len(w)))


def test_product_keeps_the_old_automaton_and_removes_dead_states():
    tab = np.where(np.arange(32).reshape(2, 16) % 5 == 0, -1, np.arange(32).reshape(2, 16) % 2)
    T, old = SW.product(tab, SW.automaton([(1, 2), (7, 7, 7)]))
    assert old[0] == 0
    assert (T >= 0).any(axis=1).all()
    for k in range(len(T)):
        for g in range(16):
            if T[k, g] >= 0:
                assert old[T[k, g]] == tab[old[k], g]

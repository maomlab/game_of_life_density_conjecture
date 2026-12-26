"""Mirror coupling (search/strip_mirror.py): the added terms cancel on every cyclic word together with its mirror image."""
import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "search"))
SW = pytest.importorskip("strip_words")
M = pytest.importorskip("strip_mirror")

LETTERS = 3                                                # the test words use 3 of the 16 letters, so that words recur
SWAP = np.arange(16)
SWAP[[1, 2]] = [2, 1]
FLIP = np.arange(16)


def _automaton(seed):
    """Variable memory: the suffix automaton of random words, nothing forbidden (forbidden words are never read: their last letter is 15)."""
    rng = np.random.default_rng(seed)
    words = [tuple(rng.integers(0, LETTERS, rng.integers(2, 6)).tolist()) + (15,) for _ in range(12)]      # 15 is never read
    return SW.automaton(words)


def _entries(go, word, laps=6):
    """The entries (state, letter) of the last lap of a cyclic word."""
    q, out = 0, []
    for i in range(laps * len(word)):
        g = word[i % len(word)]
        out.append(q * 16 + g)
        q = go[q, g]
    return np.array(out[-len(word):])


@pytest.mark.parametrize("seed", range(4))
def test_terms_cancel_on_a_word_and_its_mirror_image(seed):
    go = _automaton(seed)
    K = len(go)
    used = np.zeros(K * 16, dtype=bool)
    todo, seen = [0], {0}
    while todo:                                            # everything that the three letters reach, start state included
        q = todo.pop()
        for g in range(LETTERS):
            used[q * 16 + g] = True
            if go[q, g] not in seen:
                seen.add(go[q, g])
                todo.append(go[q, g])
    e, j, z, n, info = M.mirror_space(go, used, 6, SWAP, FLIP)
    T, _ = M.with_letters(go, 5)
    R = np.ones(len(T), dtype=bool)
    for _ in range(8):                                     # the states that recur: the solver's rows read no others
        R = np.bincount(T[R][:, :LETTERS].ravel(), minlength=len(T)) > 0
    U = np.zeros(len(T) * 16, dtype=bool)
    U.reshape(-1, 16)[R, :LETTERS] = True
    e2, j2, z2, n2, _ = M.mirror_space(np.where(np.arange(16) < LETTERS, T, -1), U, 6, SWAP, FLIP)
    assert n2 > n and n2 > 20                              # with five letters of memory more words are determined
    rng = np.random.default_rng(seed)
    alive = 0
    for tab, ee, jj, zz, nn in ((go, e, j, z, n), (T, e2, j2, z2, n2)):
        psi = np.zeros(len(tab) * 16)
        np.add.at(psi, ee, zz * rng.normal(size=nn)[jj])
        for _ in range(60):
            w = rng.integers(0, LETTERS, rng.integers(5, 14)).tolist()
            a, b = psi[_entries(tab, w)].sum(), psi[_entries(tab, w[::-1])].sum()
            assert abs(a + b) < 1e-9
            alive += abs(a) > 1e-6
    assert alive > 20                                      # the terms are not all zero


def test_known_suffix_is_true_and_complete_for_letter_memory():
    go = SW.automaton([(1, 15)])
    T, _ = M.with_letters(go, 3)
    s = M.known_suffix(np.where(np.arange(16) < LETTERS, T, -1), np.ones_like(T, dtype=bool), 4)
    rng = np.random.default_rng(0)
    w = rng.integers(0, LETTERS, 300)
    q = 0
    for i, g in enumerate(w):
        if i >= 4:
            k = s[q]
            assert (k[:3] == w[i - 1:i - 4:-1]).all() and k[3] == -1
        q = T[q, g]


@pytest.mark.parametrize("n,letters", [(4, 0), (4, 3), (5, 4)])
def test_strip_terms_cancel_on_a_strip_and_its_mirror_image(n, letters):
    """letters = 0: an automaton with memory of varying length, where some rows know too little."""
    from gol_density import strips as S
    L = pytest.importorskip("strip_implicit_lp")
    top, bot = S._topbot()
    up = np.array([L.SY.flip_pair(int(g)) for g in bot])
    cs, cf = np.array([L.SY.swap_col(d) for d in range(64)]), np.array([L.SY.flip_col(d) for d in range(64)])
    rng = np.random.default_rng(n + letters)
    cols = np.array([0, 9, 18, 36])                        # few columns, so that words recur
    pairs = np.unique(np.concatenate([top[cols], up[cols]]))
    go = SW.automaton([tuple(rng.choice(pairs, rng.integers(3, 5)).tolist()) + (15,) for _ in range(25)])
    if letters:
        go = M.with_letters(go, letters)[0]
    strips = [rng.choice(cols, rng.integers(4, 9)).tolist() for _ in range(150)]
    strips += [w[::-1] for w in strips]
    key, c, at = [], [], []
    for w in strips:
        k = kk = 0
        for i in range(6 * len(w)):
            d = w[i % len(w)]
            if i >= 5 * len(w):
                key.append((w[(i - 2) % len(w)] << 56) | (w[(i - 1) % len(w)] << 50) | (int(k) << 25) | int(kk))
                c.append(d)
            k, kk = go[k, top[d]], go[kk, up[d]]
        at.append(len(c))
    key, c = np.array(key, dtype=np.uint64), np.array(c, dtype=np.int64)
    K = len(go)
    used = np.zeros(K * 16, dtype=bool)
    used[((key >> np.uint64(25)) & np.uint64(0x1FFFFFF)).astype(np.int64) * 16 + top[c]] = True
    used[(key & np.uint64(0x1FFFFFF)).astype(np.int64) * 16 + up[c]] = True
    V, Z, m, info = M.strip_words(key, np.ones(len(key), dtype=np.uint8), c, np.arange(K), go, used, n, top, up, cs, cf)
    x = np.where(V >= 0, Z * rng.normal(size=max(m, 1))[np.maximum(V, 0)], 0)
    total = np.add.reduceat(x, [0] + at[:-1])
    half = len(strips) // 2
    assert np.abs(total[:half] + total[half:]).max() < 1e-9
    assert m > 0 and (np.abs(total) > 1e-6).any()
    if not letters:
        assert info[1] < info[0]                           # some words are only known on some rows, and left out


@pytest.mark.parametrize("n", [1, 3])
def test_letter_memory_reads_the_same_words_and_projects_on_the_old_states(n):
    go = _automaton(7)
    T, old = M.with_letters(go, n)
    ok = T >= 0
    assert old[0] == 0 and (ok == (go[old] >= 0)).all() and (old[T[ok]] == go[old][ok]).all()
    assert len(np.unique(T[ok])) == len(T) - 1             # every state but the start is entered
    rng = np.random.default_rng(1)
    last = {}
    for _ in range(300):                                   # one state, one past of n letters
        w = rng.integers(0, LETTERS, 12).tolist()
        q = 0
        for g in w:
            q = T[q, g]
        assert last.setdefault(int(q), w[-n:]) == w[-n:]


def test_selective_letters_keep_the_language_and_remember_what_they_say():
    """most[k]: at most that many letters in state k.  Same words accepted, runs over the old automaton, true letters, sizes in between."""
    rng = np.random.default_rng(3)
    go = SW.automaton([tuple(rng.integers(0, 16, rng.integers(2, 4)).tolist()) for _ in range(40)])
    n = 3
    most = rng.integers(0, n + 1, len(go))
    T, old = M.with_letters(go, n, most)
    full, _ = M.with_letters(go, n)
    assert len(go) <= len(T) <= len(full)
    assert np.array_equal(M.with_letters(go, n, np.full(len(go), n))[0], full)
    ok = T >= 0
    assert (ok == (go[old] >= 0)).all() and (old[T[ok]] == go[old][ok]).all()
    known = M.known_suffix(T, ok, n)
    longest = 0
    for _ in range(300):
        k, w = 0, []
        for g in rng.integers(0, 16, 30):
            if T[k, g] < 0:
                break
            k = T[k, g]
            w.append(int(g))
            m = int(min(most[old[k]], (known[k] >= 0).sum()))
            assert [int(x) for x in known[k][:m]] == w[::-1][:m]
            longest = max(longest, m)
    assert longest >= 2

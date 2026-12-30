"""csrc/tie_cyl.cu, search/tie_cyl.py: longest paths over the columns of x (2026-12-30, ROADMAP H.7)"""
import fcntl
import itertools
import os
import sys

import numpy as np
import pytest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'search'))
torch = pytest.importorskip('torch')
if not torch.cuda.is_available() or not os.path.exists(os.path.join(os.path.dirname(__file__), '..', 'bin', 'libtie_cyl.so')):
    pytest.skip('needs a card and bin/libtie_cyl.so', allow_module_level=True)
import tie_cyl as TC             # noqa: E402
import tie_real as TR             # noqa: E402


@pytest.fixture(autouse=True)
def card():
    with open(os.environ.get('GPU_LOCK', '/dev/null'), 'a') as f:
        if os.environ.get('GPU_LOCK'):
            fcntl.flock(f, fcntl.LOCK_EX)
        yield


def ties(block, seed=0):
    os.environ['TIE'] = 'block' if block else ''
    cls = TR.classes()
    return cls, np.random.default_rng(seed).normal(0, 0.1, TR.W)[cls]


@pytest.mark.parametrize('block', [True, False])
def test_e_is_the_one_of_the_patterns(block):
    """the sum of e over the columns of a torus = c + d . Theta of search/tie_real.py"""
    cls, t = ties(block)
    n, m, rng = 4, 9, np.random.default_rng(3)
    C = TC.Cylinder(n, t, block)
    for _ in range(20):
        x = rng.integers(0, 2, (1, n, m)).astype(np.int8)
        code = (x[0] << np.arange(n)[:, None]).sum(0)
        w = C.k + 1
        got = sum(int(C.e([np.array([code[(j + i) % m]]) for i in range(w)])[0]) for j in range(m)) / TC.ONE
        c, d = TR.rows(x, cls)
        assert abs(got - (c[0] + (d @ t)[0])) < 1e-3


@pytest.mark.parametrize('block', [True, False])
def test_sweeps_are_the_longest_paths(block):
    """vertical period 3: k sweeps from 0 against the definition, with a price that makes them settle"""
    cls, t = ties(block)
    n = 3
    C = TC.Cylinder(n, t, block)
    eps = 2 * n * TC.ONE                                     # every step pays: they settle at once and nowhere is a potential below 0
    ch, top = C.sweep(200, eps)
    assert ch == 0
    V = C.potentials().astype(np.int64)
    k, S = C.k, C.S
    s = np.random.default_rng(1).integers(0, len(V), 3000)
    cols = [(s >> n * (k - 1 - i)) & (S - 1) for i in range(k)]
    best = np.zeros(len(s), dtype=np.int64)
    for c in range(S):
        p = (c << n * (k - 1)) | (s >> n)
        best = np.maximum(best, V[p] + C.e([np.full(len(s), c)] + cols) - eps)
    assert (V[s] == best).all()


def test_the_best_cycle_is_found():
    """vertical period 3, no tie at all: the largest mean of x + F(x) - 1 over tori 3 x m by enumeration is not above what the cylinder allows, and its cycles are real patterns"""
    cls = ties(True)[0]
    t, n = np.zeros(TR.W), 3
    most = 0.0
    for m in range(3, 6):
        X = np.array(list(itertools.product([0, 1], repeat=n * m)), dtype=np.int8).reshape(-1, n, m)
        most = max(most, float((TR.rows(X, cls)[0] / (n * m)).max()))
    assert most > 0.01
    C = TC.Cylinder(n, t, True)
    ch, _ = C.sweep(64, 0)
    assert ch > 0                                            # a positive cycle: never settles
    found = C.cycles(C.potentials(), 0, 64, 100)
    means = []
    for x in found:
        x = np.tile(x, (1, -(-3 // x.shape[1])))
        means.append(float(TR.rows(x[None], cls)[0][0]) / x.size)
    top = max(means)
    assert top >= most - 1e-9
    C = TC.Cylinder(n, t, True)                              # and just above the best mean it settles
    ch, _ = C.sweep(2000, int(np.ceil((top + 1e-4) * n * TC.ONE)))
    assert ch == 0


@pytest.mark.parametrize('block', [True, False])
def test_growth_without_end_never_looks_settled(block):
    """potentials at the end of their range: 2047.99 = 2^31 / 2^20 passed for settled once (2026-12-30)"""
    C = TC.Cylinder(3, np.zeros(TR.W), block)
    for _ in range(40):
        ch, top = C.sweep(256, -3 * TC.ONE)                  # every step gains
        assert ch > 0 and top <= 1 << 30
    assert top == 1 << 30


@pytest.mark.parametrize('n, block', [(4, True), (5, True), (6, True), (7, True), (3, False), (4, False)])
def test_no_potential_is_more_than_a_path_gives(n, block):
    """V rises only to what the best state before it gives, and those only rise: V(s) <= max of V(before) + e, for every s that has risen.  Threads read what others had overwritten from 64 on, n >= 6 (2026-12-30)"""
    C, k = TC.Cylinder(n, ties(block, 3)[1], block), 4 if block else 6
    C.sweep(6, TC.ONE // 4)
    V = C.potentials().astype(np.int64)
    up = np.flatnonzero(V > 0)
    assert len(up) > 100
    s = np.random.default_rng(0).choice(up, min(len(up), 4000), replace=False).astype(np.int64)
    c1 = np.arange(C.S)[:, None]
    cols = [np.broadcast_to((s >> n * (k - 1 - i)) & (C.S - 1), (C.S, len(s))) for i in range(k)]
    best = (V[c1 << n * (k - 1) | (s >> n)[None, :]] + C.e([np.broadcast_to(c1, cols[0].shape)] + cols) - TC.ONE // 4).max(0)
    assert (V[s] <= best).all()

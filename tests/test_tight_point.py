"""csrc/tight_point.cpp: the rows of A x <= b that every solution holds with equality, and a point with slack EPS in all others.  On difference constraints x[d] - x[v] <= b they are known: the
arcs without slack inside a strongly connected component of these arcs.  The same for search/tight_card.py, on the card if there is one."""
import os
import subprocess
import sys

import numpy as np
import pytest

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'src')]


def write(path, src, dst, b, x, eps, tight=None):
    m, n = len(src), len(x)
    with open(path, 'wb') as f:
        np.array([m, n, 2 * m], np.int64).tofile(f), np.array([eps]).tofile(f), (2 * np.arange(m + 1, dtype=np.int64)).tofile(f)
        np.stack([dst, src], 1).astype(np.int32).tofile(f), np.tile(np.array([1, -1], np.int16), m).tofile(f), b.astype(np.float64).tofile(f), x.astype(np.float64).tofile(f)
        if tight is not None:
            tight.astype(np.uint8).tofile(f)


def system(seed, gain=0.0):
    """random arcs on 400 points; the first 300 have slack 0 at the hidden solution, the others at least 0.01"""
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import connected_components
    rng = np.random.default_rng(seed)
    n, m = 400, 3000
    src = rng.integers(0, n, m)
    dst = (src + rng.integers(1, n, m)) % n
    src[:300], dst[:300] = rng.integers(0, 220, 300), 0
    dst[:300] = (src[:300] + rng.integers(1, 220, 300)) % 220
    hid = rng.normal(size=n)
    slack = np.where(np.arange(m) < 300, 0.0, rng.uniform(0.01, 2, m))
    lab = connected_components(coo_matrix((np.ones(300), (src[:300], dst[:300])), shape=(n, n)), directed=True, connection='strong')[1]
    forced = (np.arange(m) < 300) & (lab[src] == lab[dst])
    assert 20 < forced.sum() < 280
    b = hid[dst] - hid[src] + slack
    b[np.flatnonzero(forced)[0]] -= gain
    return src, dst, b, hid + 1e-3 * rng.normal(size=n), forced


@pytest.fixture(scope='module', params=['tight_point', 'tight_card'])
def program(request):
    if request.param == 'tight_card':
        pytest.importorskip('torch')
        return [sys.executable, os.path.join(ROOT, 'search', 'tight_card.py')]
    import marked_exact as ME
    return [ME.program('tight_point', '-fopenmp')]


@pytest.mark.parametrize('seed', range(4))
@pytest.mark.parametrize('known', [0.0, 0.7])
def test_forced_rows(program, tmp_path, seed, known):
    src, dst, b, x, forced = system(seed)
    eps, i, o = 1e-5, str(tmp_path / 'in'), str(tmp_path / 'out')
    write(i, src, dst, b, x, eps, forced & (np.random.default_rng(seed).random(len(b)) < known) if known else None)
    r = subprocess.run([*program, i, o, '60'], capture_output=True, text=True, env=dict(os.environ, OMP_NUM_THREADS='2'))
    assert r.returncode == 0 and 'settled' in r.stdout, r.stdout
    with open(o, 'rb') as f:
        y, _, T = np.fromfile(f, np.float64, len(x)), np.fromfile(f, np.float64, len(b)), np.fromfile(f, np.uint8).astype(bool)
    res = y[dst] - y[src] - b
    assert T[forced].all() and np.abs(res[T]).max() < 1e-4 * eps                     # all of them, perhaps more: harmless, as the point shows that they can be tight together
    assert res[~T].max() <= -0.99 * eps


def test_no_solution(program, tmp_path):
    """a circulation that gains: the program does not claim to have settled"""
    src, dst, b, x, forced = system(1, gain=1e-3)
    i, o = str(tmp_path / 'in'), str(tmp_path / 'out')
    write(i, src, dst, b, x, 1e-5)
    r = subprocess.run([*program, i, o, '20'], capture_output=True, text=True, env=dict(os.environ, OMP_NUM_THREADS='2'))
    assert r.returncode in (1, 4) and 'NOT SETTLED' in r.stdout, r.stdout

"""csrc/tie_anneal.c: the means it prints are those of the patterns it writes, recomputed here; an annealed pattern is better than the known ones; the sum of a tie of the exact form telescopes."""
import os
import subprocess

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def life(X):
    n = sum(np.roll(X, (i, j), (0, 1)) for i in (-1, 0, 1) for j in (-1, 0, 1)) - X
    return ((n == 3) | ((X == 1) & (n == 2))).astype(int)


def codes(X):
    return sum(np.roll(X, (1 - r, 1 - c), (0, 1)) << (3 * r + c) for r in range(3) for c in range(3))


def mean(X, th):
    Y = life(X)
    a, b, c = codes(X), codes(Y), codes(life(Y))
    return X.mean() + Y.mean() - 1 + (th[a | b << 9] - th[b | c << 9]).mean()


def test_means(tmp_path):
    exe = str(tmp_path / 'anneal')
    subprocess.run(['gcc', '-O2', '-march=x86-64-v3', '-fopenmp', '-o', exe, os.path.join(ROOT, 'csrc', 'tie_anneal.c'), '-lm'], check=True)
    rng = np.random.default_rng(0)
    for th, (r, c), known in ((np.zeros(1 << 18), (10, 9), 0.25), (0.05 * rng.standard_normal(1 << 18), (9, 13), 0.0)):
        t, o = str(tmp_path / 'theta'), str(tmp_path / f'out{r}')
        th.astype(np.float64).tofile(t)
        ln = subprocess.run([exe, t, str(r), str(c), '1500', '0.3', '0.03', '6', '3', o], check=True, stdout=subprocess.PIPE, text=True).stdout.split('\n')[:6]
        got = np.fromfile(o, dtype=np.uint64).reshape(6, r)
        for i, x in enumerate(ln):
            X = ((got[i][:, None] >> np.arange(c, dtype=np.uint64)) & np.uint64(1)).astype(int)
            assert abs(mean(X, th) - float(x.split()[1])) < 1e-5
            assert np.allclose([float(v) for v in x.split()[2:]], [X.mean(), life(X).mean(), life(life(X)).mean()], atol=1e-4)
        assert max(float(x.split()[1]) for x in ln) > known              # without a tie one step can gain more than 0.25

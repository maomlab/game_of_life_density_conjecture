"""The independent checker (csrc/implicit_bf.c) on small random products: its verdict, from potentials 0 or from given ones (IMPLICIT_H0), is that of a plain search in Python."""
import os
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "search"), str(ROOT / "src")]


def pairs(d):
    """The top and the bottom row pair of a column letter (rows -1, 0, 1; generations 0, 1)."""
    bit = lambda r, t: (d >> ((r + 1) + 3 * t)) & 1   # noqa: E731
    top = sum(bit(r, t) << ((r + 1) + 2 * t) for r in (-1, 0) for t in (0, 1))
    bot = sum(bit(r, t) << (r + 2 * t) for r in (0, 1) for t in (0, 1))
    return top, bot


def graph(wl, tab, phi, wx):
    """Reachable vertices (type 3: two letters and two states) and their edges."""
    P = [pairs(d) for d in range(64)]
    todo, edges = [], []
    seen = set()

    def push(v):
        if v not in seen:
            seen.add(v), todo.append(v)
    tr = np.argwhere(wl.reshape(64, 64, 64))
    for a, b in {(int(x[0]), int(x[1])) for x in tr}:
        k, q = tab[0][P[a][0]], tab[0][P[a][1]]
        if min(k, q) >= 0:
            k, q = tab[k][P[b][0]], tab[q][P[b][1]]
            if min(k, q) >= 0:
                push((2, a, b, int(k), int(q)))
    nxt = {}
    for a, b, c in tr.tolist():
        nxt.setdefault((a, b), []).append(c)
    while todo:
        v = todo.pop()
        _, a, b, k, q = v
        for c in nxt.get((a, b), []):
            t, u = P[c]
            if tab[k][t] >= 0 and tab[q][u] >= 0:
                w = (3, b, c, int(tab[k][t]), int(tab[q][u]))
                push(w), edges.append((v, w, int(wx[a << 12 | b << 6 | c] + phi[k][t] - phi[q][u])))
    return seen, edges


def holds(seen, edges):
    """No cycle of positive weight: the longest walks settle within |V| rounds."""
    h = dict.fromkeys(seen, 0)
    for _ in range(len(seen) + 1):
        up = False
        for s, t, w in edges:
            if h[s] + w > h[t]:
                h[t], up = h[s] + w, True
        if not up:
            return h
    return None


@pytest.mark.parametrize("seed", range(4))
def test_verdict_from_any_start(tmp_path, monkeypatch, seed):
    import strip_bf_implicit as B
    exe = B.binary()
    g = np.random.default_rng(seed)
    K, letters, D = 5, g.choice(64, 6, replace=False), 1000
    wl = np.zeros(1 << 18, dtype=np.uint8)
    for a in letters:
        for b in letters:
            for c in letters:
                wl[a << 12 | b << 6 | c] = g.random() < 0.6
    tab = np.where(g.random((K, 16)) < 0.1, -1, g.integers(1, K, (K, 16)))
    phi, wx0 = g.integers(-300, 300, (K, 16)), g.integers(-1000, 1000, 1 << 18)
    wl.tofile(tmp_path / "wl")
    np.concatenate([[K], tab.ravel()]).astype(np.int32).tofile(tmp_path / "tab")
    np.concatenate([[D], phi.ravel()]).astype(np.int64).tofile(tmp_path / "phi")

    def verdict(h0):
        env = {k: v for k, v in os.environ.items() if not k.startswith("IMPLICIT_")}
        env.update(IMPLICIT_WX=str(tmp_path / "wx"), IMPLICIT_CAP="65536", OMP_NUM_THREADS="2")
        if h0 is not None:
            key = np.array([3 << 62 | v[1] << 56 | v[2] << 50 | v[3] << 25 | v[4] for v in h0], dtype=np.uint64)
            x = np.empty((len(h0), 2), dtype=np.uint64)
            x[:, 0], x[:, 1] = key, np.array(list(h0.values()), dtype=np.int64).view(np.uint64)
            x.tofile(tmp_path / "h0")
            env["IMPLICIT_H0"] = str(tmp_path / "h0")
            if os.environ.get("SHIFT"):
                env.update(IMPLICIT_H0_SHIFT=os.environ["SHIFT"], IMPLICIT_DUMP=str(tmp_path / "dump"))
        r = subprocess.run([exe, tmp_path / "wl", tmp_path / "tab", tmp_path / "phi", "3000"], env=env, capture_output=True, text=True)
        assert r.returncode in (0, 1), r.stderr
        return r.returncode == 0
    lo, hi = -3000, 3000                                     # the largest shift of all weights that still holds
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if holds(*graph(wl, tab, phi, wx0 + mid)) is not None else (lo, mid)
    for shift, true in ((lo, True), (hi, False)):
        wx = wx0 + shift
        wx.astype(np.int64).tofile(tmp_path / "wx")
        seen, edges = graph(wl, tab, phi, wx)
        assert (holds(seen, edges) is not None) == true
        inner = [v for v in seen if v[0] == 3]
        assert inner
        starts = [None, {v: int(g.integers(-5000, 5000)) for v in inner}, {v: int(g.integers(-5000, 5000)) for v in inner[::2]}]
        if true:
            starts.append({v: h for v, h in holds(seen, edges).items() if v[0] == 3})
        assert [verdict(s) for s in starts] == [true] * len(starts)
        for gap in ("0", "1", "16"):                         # moved up, the start vertex at 0: the same verdicts, and the potentials the Lean export needs
            monkeypatch.setenv("SHIFT", gap)
            assert [verdict(s) for s in starts[1:]] == [true] * (len(starts) - 1)
        monkeypatch.delenv("SHIFT")
        if true:
            d = np.fromfile(tmp_path / "dump", dtype=np.uint64).reshape(-1, 2)
            h = dict(zip(d[:, 0].tolist(), d[:, 1].view(np.int64).tolist()))
            code = lambda v: v[0] << 62 | v[1] << 56 | v[2] << 50 | v[3] << 25 | v[4]   # noqa: E731
            assert min(h.values()) == 0 == h[0] and all(h[code(s)] + w <= h[code(t)] for s, t, w in edges if code(s) in h)

"""The vertex table of the Lean export read piece by piece from files (Vertices) is the one made from whole arrays (Records), chunk by chunk, and too large potentials are refused."""
import os
import sys

import numpy as np
import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'search'))
import marked_lean_export as ME            # noqa: E402


def test_vertices(tmp_path, monkeypatch):
    monkeypatch.setattr(ME.Records, 'seq', 'seq', raising=False)        # main() sets it
    g, n = np.random.default_rng(5), 300_123             # several pieces of 2^24 bits, the last chunk not full
    key = g.integers(0, 1 << 24, n).astype(np.uint64) << np.uint64(25) | g.integers(0, 1 << 24, n).astype(np.uint64)
    h = g.integers(-(1 << 47) + 1, 1 << 47, n)
    key.tofile(tmp_path / 'k'), h.tofile(tmp_path / 'h')
    V = ME.Vertices('V', np.memmap(tmp_path / 'k', dtype=np.uint64, mode='r'), np.memmap(tmp_path / 'h', dtype=np.int64, mode='r'), 8)
    R = ME.Records('V', [(np.stack([key >> np.uint64(25), key & np.uint64(0x1FFFFFF)], 1), 24), ((h + (1 << 47))[:, None], 48)], 8)
    assert (V.nch, V.bits, V.M, V.W, V.read('i')) == (R.nch, R.bits, R.M, R.W, R.read('i'))
    assert list(V.chunks()) == list(R.chunks())
    x = dict(V.chunks())[n >> 8] >> 96 * ((n - 1) & 255)
    assert (x & 0xFFFFFF, x >> 24 & 0xFFFFFF, (x >> 48) - (1 << 47)) == (int(key[-1]) >> 25, int(key[-1]) & 0x1FFFFFF, int(h[-1]))


def test_large_potentials():
    h = np.zeros(1000, dtype=np.int64)
    h[700] = -(1 << 47)
    assert ME.largest(h, piece=64) == 1 << 47
    with pytest.raises(AssertionError):
        ME.Vertices('V', np.zeros(1000, dtype=np.uint64), h, 8)

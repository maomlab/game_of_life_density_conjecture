"""AFTER in search/marked_grow.py: which round of another unit a new one begins with (2026-12-30, unit 305)"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'search'))
import marked_grow as G             # noqa: E402


def test_newest_needs_table_and_point(tmp_path):
    d = str(tmp_path)
    assert G.newest(d + '/none') is None and G.newest(d) is None
    for f in ('p2.npz', 'g2.table.npz', 'p3.npz', 'p2m.npz', 'g4.table.npz', 'p10.npz', 'g10.table.npz'):
        open(f'{d}/{f}', 'w').close()
    assert G.newest(d) == 10                                 # by number, not by name; round 3 has no table, round 4 no point
    os.remove(f'{d}/p10.npz')
    assert G.newest(d) == 2


def test_no_round_yet_falls_back_to_the_seed(tmp_path):
    out, other = tmp_path / 'new' / 'grow', tmp_path / 'old' / 'grow'
    out.mkdir(parents=True), other.mkdir(parents=True)
    assert not G.adopt(str(out), str(tmp_path / 'absent'), 'all')
    for f in ('p0.npz', 'g0.table.npz'):                     # round 0 is only the seed again
        np.savez(other / f, key=np.zeros(1))
    assert not G.adopt(str(out), str(other), 'all') and os.listdir(out) == []


def test_a_point_that_vanishes_is_tried_again(tmp_path, monkeypatch):
    out, other = tmp_path / 'new' / 'grow', tmp_path / 'old' / 'grow'
    out.mkdir(parents=True), other.mkdir(parents=True)
    np.savez(other / 'g1.table.npz', tab=np.zeros(1))
    (other / 'p1.npz').write_bytes(b'cut off')               # half a file
    waits = []

    def sleep(s):
        waits.append(s)
        os.remove(other / 'p1.npz')                          # the other unit has gone on, and this one finds nothing: the seed
    monkeypatch.setattr(G.time, 'sleep', sleep)
    assert not G.adopt(str(out), str(other), 'all') and waits == [60]

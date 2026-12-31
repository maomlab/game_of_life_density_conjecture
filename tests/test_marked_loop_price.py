"""search/marked_loop.py: the price of merging follows the rate at which the value falls (no card)."""
import os
import sys

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'search'))


def test_price_follows_the_rate(tmp_path, monkeypatch):
    import marked_loop as L
    D = str(tmp_path)
    monkeypatch.setenv('MERGE', '0.5')
    monkeypatch.delenv('MERGE_MOST', raising=False)
    (tmp_path / 'values').write_text('1 1000 0.004\n2 2000 0.001\n3 4000 0.0009\n4 4010 0.0005\n5 8000 -0.00001\n6 9000')
    assert L.price(D, 3) == 0.5                              # fixed
    monkeypatch.setenv('MERGE_MOST', '3')
    assert L.price(D, 3) == pytest.approx(2)                 # value ~ rows^-2
    assert L.price(D, 4) == 0.5                              # slower than the least
    assert L.price(D, 5) == 0.5                              # hardly any growth since the last round: judged from round 2 on, and slow
    assert L.price(D, 6) == 3                                # at 0: the most
    assert L.price(D, 7) == 0.5                              # a line cut off, or no such round
    assert L.price(str(tmp_path / 'none'), 3) == 0.5


def test_price_does_not_stop_the_growth(tmp_path, monkeypatch):
    """unit 296, 2026-12-31: a price of 1.08 from two rounds of nearly the same size took a third of the rows, as many as the split added"""
    import marked_loop as L
    monkeypatch.setenv('MERGE', '0.25')
    monkeypatch.setenv('MERGE_MOST', '3')
    (tmp_path / 'values').write_text('1 22986986969 0.00078325\n2 24663613877 0.00072591\n3 23801005942 0.00071\n4 29900000000 0.00065\n5 37700000000 0.0004\n')
    assert [L.price(str(tmp_path), r) for r in (2, 3, 4, 5)] == [0.25] * 4
    assert L.price(str(tmp_path), 6) == pytest.approx(2.0945, abs=1e-3)      # a real fall over 26 % more rows

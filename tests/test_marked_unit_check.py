"""search/marked_unit.py: the independent check is not begun where its steps do not fit into STORE_GB (no card)."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'search'))


def test_check_is_left_out_where_it_does_not_fit(tmp_path, monkeypatch, capsys):
    import marked_unit as MU
    calls = []
    monkeypatch.setattr(MU, 'hint', lambda *a: None)
    monkeypatch.setattr(MU, 'run', lambda *a, **k: calls.append(k))
    g, x = str(tmp_path / 'g'), str(tmp_path / 'x')
    np.array([10 ** 9, 25 * 10 ** 9], dtype=np.int64).tofile(g + '.meta')
    bits, gb = MU.check_needs(10 ** 9, 25 * 10 ** 9)
    assert bits == 32 and 310 < gb < 330
    half = MU.check_needs(10 ** 9, 25 * 10 ** 9, True)
    assert half[0] == 31 and 155 < half[1] < 165
    monkeypatch.setenv('STORE_GB', '150')
    assert not MU.checked('all', g, x) and not calls and not os.path.exists(x + '.checked')
    assert 'not checked independently' in capsys.readouterr().out
    monkeypatch.setenv('STORE_GB', '330')
    assert MU.checked('all', g, x) and calls[0]['LOG2CAP'] == '32' and calls[0]['FOLD'] == '0' and os.path.exists(x + '.checked')
    assert MU.checked('all', g, x) and len(calls) == 1       # done once
    os.remove(x + '.checked')
    monkeypatch.setenv('STORE_GB', '300')                    # only the folded graph fits
    assert MU.checked('all', g, x) and calls.pop()['FOLD'] == '1' and len(calls) == 1
    os.remove(x + '.checked')
    open(g + '.gone', 'w').close()                           # the pruning wrote down the blocks that went: a check without steps, even in less memory
    monkeypatch.setenv('STORE_GB', '60')
    assert MU.closed_needs(10 ** 9)[0] == 31 and 20 < MU.closed_needs(10 ** 9)[1] < 40
    assert MU.checked('all', g, x) and calls.pop()['CLOSED'] == '1' and calls.pop() == {} and len(calls) == 1
    os.remove(x + '.checked')
    monkeypatch.delenv('STORE_GB')
    monkeypatch.setenv('CHECK_LOG2CAP', '29')
    assert MU.checked('all', g, x) and calls[1]['LOG2CAP'] == '29'

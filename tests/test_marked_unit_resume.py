"""search/marked_unit.py, finish: an exact stage that is cut off in its second phase goes on with the same part and its saved point; a next part starts the second phase anew (no card)."""
import os
import sys

import numpy as np
import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'search'))


class Cut(BaseException):
    """the job ends"""


def test_exact_stage_goes_on(tmp_path, monkeypatch):
    import marked_unit as MU
    x, g, p, calls, ends = str(tmp_path / 'x'), str(tmp_path / 'g'), str(tmp_path / 'point.npz'), [], []
    np.savez(p, eta=0.0, dual=0.0, kkt=1e-6)
    np.savez(tmp_path / 'last0.npz', a=0)
    monkeypatch.setenv('ROWGEN', '1')
    phase2 = x + '.sub.phase2.npz'

    def run(script, *a, **k):
        what = a[0] if script == 'marked_work_exact.py' else script
        calls.append((what, os.path.basename(a[2]) if what == 'part' else os.path.exists(phase2)))
        how = ends.pop(0) if ends else None
        if script == 'marked_exact.py':
            open(phase2, 'w').close()                        # it saves its point as it goes
        if how == 'next':                                    # rows outside the part are violated
            np.savez(x + '.next.npz', a=1)
            raise SystemExit('violated')
        if how == 'cut':
            raise Cut
        if what == 'whole':
            open(x + '.exact.npz', 'w').close()
    monkeypatch.setattr(MU, 'run', run)
    monkeypatch.setattr(MU, 'checked', lambda *a: True)
    go = lambda: MU.finish('all', g, p, x)   # noqa: E731

    ends[:] = [None, 'cut']                                  # cut off in phase 2 of the first part
    with pytest.raises(Cut):
        go()
    assert calls == [('part', 'last0.npz'), ('marked_exact.py', False)]
    calls.clear()
    ends[:] = ['cut']                                        # again: the same part, the saved point is there
    with pytest.raises(Cut):
        go()
    assert calls == [('marked_exact.py', True)]
    calls.clear()
    os.symlink(tmp_path, str(tmp_path) + '.link')            # the same folder by another path, as inside and outside the container: still the same part
    x, there = str(tmp_path) + '.link/x', x
    ends[:] = ['cut']
    with pytest.raises(Cut):
        go()
    assert calls == [('marked_exact.py', True)]
    x = there
    calls.clear()
    ends[:] = [None, 'next', None, 'cut']                    # it comes out, but rows outside are violated: the next part, without the old point, and cut off there
    with pytest.raises(Cut):
        go()
    assert calls == [('marked_exact.py', True), ('whole', True), ('part', 'x.next.npz'), ('marked_exact.py', False)]
    assert os.path.exists(x + '.sub.phase2.old.npz')         # set aside, not deleted
    calls.clear()
    ends[:] = [None, 'next', 'cut']                          # goes on with the second part; the third is cut off while it is chosen
    with pytest.raises(Cut):
        go()
    assert calls == [('marked_exact.py', True), ('whole', True), ('part', 'x.next.npz')]
    calls.clear()
    go()                                                     # so it is chosen again
    assert calls == [('part', 'x.next.npz'), ('marked_exact.py', False), ('whole', True)]
    assert os.path.exists(x + '.exact.npz')
    os.remove(x + '.exact.npz')
    calls.clear()
    np.savez(tmp_path / 'last0.npz', a=2)                    # another point at the start: nothing of the old parts is used
    for f in ('x.from.npz',):
        os.remove(tmp_path / f)
    go()
    assert calls == [('part', 'last0.npz'), ('marked_exact.py', False), ('whole', True)]

"""The rows inside the blocks (GolDensity/StripTiesRows.lean): the modules that csrc/marked_lean.c writes, read back, hold exactly the rows of the tables that it wrote before (.vedge, .vsil).
Needs a finished export with both: env MARKED_LEAN_WORK=PREFIX of the work files (with .vedge), e.g. runs/lean-ties/nd90/w on scratch."""
import os
import re
import subprocess

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WORK = os.environ.get('MARKED_LEAN_WORK', '/scratch/maom_root/maom/maom/gol-density/runs/lean-ties/nd90/w')


@pytest.mark.skipif(not os.path.exists(WORK + '.vedge') or not os.path.exists(os.path.join(ROOT, 'bin', 'marked_lean')), reason='no finished export here')
@pytest.mark.parametrize('first', [0, 60, 'last'])
def test_rows_in_the_blocks_are_those_of_the_tables(tmp_path, first):
    size, per = 1024, 8
    deg = np.fromfile(WORK + '.vdeg', dtype=np.uint16).astype(np.int64)
    at, nv = np.concatenate([[0], np.cumsum(deg)]), len(deg)
    edge, sil = np.memmap(WORK + '.vedge', dtype=np.uint64, mode='r'), np.memmap(WORK + '.vsil', dtype=np.uint32, mode='r').reshape(-1, 4)
    k = (nv - 1) // (size * per) if first == 'last' else first
    subprocess.run([os.path.join(ROOT, 'bin', 'marked_lean'), WORK, 'rows', 'T', str(tmp_path), str(k), str(k + 1), str(size), str(per)], check=True)
    text = (tmp_path / f'StripTV{k}.lean').read_text()
    lists = re.findall(r'def T_R(\d+) : List ℕ := \[(.*?)\]', text)
    lo, hi = k * size * per, min(nv, (k + 1) * size * per)
    assert [int(a) for a, _ in lists] == list(range(lo, hi, size))
    rows = [int(x, 16) for _, b in lists for x in b.split(', ')]
    assert len(rows) == hi - lo
    for i, r in zip(range(lo, hi), rows):
        n = r & 65535
        f = [r >> 16 + 44 * t & (1 << 44) - 1 for t in range(n + 4)]
        assert r >> 16 + 44 * (n + 4) == 0 and n == deg[i]
        assert f[:n] == edge[at[i]:at[i + 1]].tolist() and [x >> 12 for x in f[n:]] == sil[i].tolist() and all(x & 4095 == 0 for x in f[n:])
    assert f'WUpTo T TX {lo}) : MPack.WUpTo T TX {hi} :=' in text and text.count('(m := ') == len(lists)

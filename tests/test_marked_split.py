"""Splitting marked tables by the multipliers (csrc/marked_defect.c, search/marked_split.py), with silent steps, and carrying points between tables (search/marked_lp.py lift, strip_joint_table.py)."""
import os
import subprocess
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]
from test_marked_strips import problem   # noqa: E402, F401


def steps(ed, T):
    """for every row what each pair does, (state, letter) or None if it waits, and where the pairs are in the target: [(top goes to the top half?, weight), ...]"""
    import marked_graph as MG
    import strip_sym as SY
    from gol_density import strips as S
    TOP, BOT = S._topbot()
    tb = [SY.flip_pair(int(g)) for g in BOT]
    w = np.arange(1 << 18)
    x, y = [(w >> 12) >> s & 7 | ((w >> 6) >> s & 7) << 3 | (w >> s & 7) << 6 for s in (0, 3)]
    n = np.array([bin(i).count('1') for i in range(512)])[y & ~16]
    own = ((n == 3) | ((y >> 4 & 1 == 1) & (n == 2))) ^ (x >> 4 & 1 == 1)
    key, tab, out = [int(k) for k in ed['key']], T['tab'], []
    src = np.repeat(np.arange(len(key)), ed['deg'])
    fc = [SY.flip_col(d) for d in range(64)]
    mk = lambda a, b, k, q: a << 56 | b << 50 | k << 25 | q   # noqa: E731
    for e, v in enumerate(src):
        z, c, bits = key[v], int(ed['c'][e]), int(ed['blk'][v]) >> 30
        a, b, k, q, l = z >> 56, z >> 50 & 63, z >> 25 & 0x1FFFFFF, z & 0x1FFFFFF, c & 63
        if bits & 1 and c & 64:
            p, r, to = (k, l), None, (a, b, int(tab[k, l]), q)
        elif bits & 2 and c & 128:
            p, r, to = None, (q, l), (a, b, k, int(tab[q, l]))
        else:
            o = int(own[a << 12 | b << 6 | l])
            p, r = (k, int(TOP[l]) | (c >> 6 & 1) << 4 | o << 5), (q, int(tb[l]) | (c >> 7) << 4 | o << 5)
            to = (b, l, int(tab[p]), int(tab[r]))
        d = int(ed['dst'][e]) & 0x7FFFFFFF
        how = [h for h, x_ in ((True, mk(*to)), (False, mk(fc[to[0]], fc[to[1]], to[3], to[2]))) if x_ == key[d]]
        assert how
        out.append((int(v), d, p, r, [(h, 1 / len(how)) for h in how]))
    return out, MG


@pytest.mark.parametrize('name', ['words', 'drop'])
def test_two_step_masses(problem, name, tmp_path):   # noqa: F811
    """what a pair does after a step, looked up behind the silent steps of the other pair: against a walk through the graph by hand"""
    T = problem[2][name][0]
    import marked_graph as MG
    g = str(tmp_path / 'g')
    MG.build(T, problem[1], g, 22)
    ed = MG.load(g)
    rows, _ = steps(ed, T)
    mu = np.random.default_rng(3).random(len(rows)).astype(np.float32)
    mu.tofile(g + '.mu')
    subprocess.run([MG.binary('marked_defect'), g, g + '.mu', g + '.m'], check=True)
    ctx, M = np.fromfile(g + '.m.ctx', dtype=np.int64), np.fromfile(g + '.m.m').reshape(-1, 64)
    out = [[] for _ in ed['key']]
    for e, r in enumerate(rows):
        out[r[0]].append(e)
    total = [float(sum(mu[e] for e in q)) for q in out]
    memo = {}

    def ahead(v, top):                                       # the next step of this pair from the vertex: its letters with their shares
        if (v, top) not in memo:
            d = np.zeros(64)
            for e in out[v]:
                _, to, p, r, how = rows[e]
                me = p if top else r
                if me is not None:
                    d[me[1]] += mu[e] / total[v]
                else:
                    for same, w in how:
                        d += w * mu[e] / total[v] * ahead(to, top == same)
            memo[v, top] = d
        return memo[v, top]
    want, waits = np.zeros((64 * len(T['tab']), 64)), 0
    for e, (v, to, p, r, how) in enumerate(rows):
        for me, top in ((p, True), (r, False)):
            if me is None:
                waits += 1
                continue
            for same, w in how:
                want[me[0] * 64 + me[1]] += w * mu[e] * ahead(to, top == same)
    assert (waits > 0) == (name == 'drop')
    got = np.zeros_like(want)
    got[ctx] = M
    assert np.abs(got - want).max() < 1e-4 * want.max()


def test_joint_table_and_rejections():
    """the joint table runs both tables at once; the automaton of the rejected words rejects the same words"""
    import strip_joint_table as JT
    rng = np.random.default_rng(5)

    def some(n):
        t = rng.integers(0, n, (n, 16))
        t[rng.random((n, 16)) < 0.03] = -1
        return t.astype(np.int32)

    def run(tab, words):
        s = np.zeros(len(words), dtype=np.int64)
        for j in range(words.shape[1]):
            s = np.where(s >= 0, tab[np.maximum(s, 0), words[:, j]], -1)
        return s
    A, B, words = some(12), some(7), rng.integers(0, 16, (4000, 9))
    J, a, b = JT.joint(A, B), run(A, words), run(B, words)
    j = run(J['tab'], words)
    assert ((j >= 0) == ((a >= 0) & (b >= 0))).all() and (j >= 0).any() and (j < 0).any()
    assert (J['fine'][j[j >= 0]] == a[j >= 0]).all() and (J['old'][j[j >= 0]] == b[j >= 0]).all()
    cls, small = JT.rejections(J['tab'])
    r = run(small, words)
    assert ((r >= 0) == (j >= 0)).all() and (cls[j[j >= 0]] == r[j >= 0]).all() and len(small) <= len(J['tab'])


@pytest.mark.parametrize('name', ['words', 'drop'])
def test_multipliers_as_lists(problem, name, tmp_path):   # noqa: F811
    """csrc/marked_defect.c: rows from places and values are the rows of the dense file, bit for bit up to the order of the sums; and rows added by a split against a count by hand"""
    import marked_graph as MG
    g = str(tmp_path / 'g')
    MG.build(problem[2][name][0], problem[1], g, 22)
    ed = MG.load(g)
    rng = np.random.default_rng(5)
    mu = np.where(rng.random(len(ed['c'])) < 0.4, rng.random(len(ed['c'])), 0).astype(np.float32)
    mu.tofile(g + '.mu')
    MG.write_lists(g + '.lists', np.arange(len(mu)), mu)
    for f, o in (('.mu', '.a'), ('.lists', '.b')):
        subprocess.run([MG.binary('marked_defect'), g, g + f, g + o], check=True)
    assert np.array_equal(np.fromfile(g + '.a.ctx', dtype=np.int64), np.fromfile(g + '.b.ctx', dtype=np.int64))
    assert np.abs(np.fromfile(g + '.a.m') - np.fromfile(g + '.b.m')).max() < 1e-12 * mu.sum()
    np.array([len(mu)], dtype=np.int64).tofile(g + '.bad.at')
    np.ones(1, dtype=np.float32).tofile(g + '.bad.val')
    assert subprocess.run([MG.binary('marked_defect'), g, g + '.bad', g + '.c'], stderr=subprocess.DEVNULL).returncode


def test_separate_in_c():
    """csrc/marked_separate.c against search/strip_split.py: the same separated mass a state and the same side of every entry that is not 0 up to rounding"""
    import marked_split as MS
    import strip_split as SS
    rng = np.random.default_rng(11)
    n, m, GF = 60, 900, np.asarray(MS.GF)
    k, own = np.sort(rng.integers(0, n, m)), rng.random(n) < 0.3
    k = k[rng.permutation(m)]
    D = rng.normal(size=(m, 64)) * (rng.random((m, 64)) < 0.2) / m
    D[own[k]] = (D - D[:, GF])[own[k]]
    by = np.argsort(k, kind='stable'), np.concatenate([[0], np.cumsum(np.bincount(k, minlength=n))])
    for sign in (-1, 1):
        a, va = MS.separate(D, by, own, sign)
        b, vb = SS.separate(D, k, n, lambda x: np.where(own[:, None], (x + sign * x[:, GF]) / 2, x))
        assert va.sum() > 0 and np.abs(va - vb).max() < 1e-12
        big = np.abs(b) > 1e-12
        assert np.array_equal(np.sign(a[big]), np.sign(b[big]))


@pytest.mark.parametrize('name', ['words', 'drop'])
def test_build_and_prune_in_one_program(problem, name, tmp_path):   # noqa: F811
    """csrc/marked_build.c writes what csrc/marked_orbits.c and csrc/marked_prune.c write after each other"""
    import marked_graph as MG
    T, a, b = problem[2][name][0], str(tmp_path / 'a'), str(tmp_path / 'b')
    MG.build(T, problem[1], a + 'u', 22)
    MG.prune(a + 'u', a)
    MG.build_pruned(T, problem[1], b, 22)
    for e in ('meta', 'key', 'deg', 'c', 'dst', 'blk', 'tab', 'last', 'wl'):
        assert open(f'{a}.{e}', 'rb').read() == open(f'{b}.{e}', 'rb').read(), e
    assert np.fromfile(a + 'u.meta', dtype=np.int64)[1] > np.fromfile(b + '.meta', dtype=np.int64)[1] > 0 or name == 'words'

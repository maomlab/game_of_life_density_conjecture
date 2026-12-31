"""Tables over 64 letters for strips with a third generation (marks where F(F(x)) != x), and their step graph (csrc/marked_orbits.c).  2026-12-27, ROADMAP P.1.

A table is a dict: tab (K x 64, a letter = g | mark of the outer cell << 4 | of the inner cell << 5, both of the column before), last (K: the last three letters, 6 bits each, the oldest first;
the marks of the oldest are not used and stored as 0).  State 0 is the start, treated as if only dead cells without marks had been read: the seeds of the graph read three letters first.
usage: marked_graph.py SECTOR.npy|all NG NM OUT [count]        the table of the last NG letters with the marks of the last NM letters, and its graph"""
import os
import re
import subprocess
import sys

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'src'), os.path.join(ROOT, 'search')]
KEEP = (1 << 12) - 1 | 15 << 12                             # the bits of last that are used: all but the marks of the oldest letter


def bound(n, D):
    """1/2 + n / (2 D) with nine digits, rounded up: what eta = n / D proves"""
    q = -((-(D + n) * 10**9) // (2 * D))
    return f'{q // 10**9}.{q % 10**9:09d}'


def step_last(last, e):
    return ((last << 6) | e) & KEEP


def local(ng, nm):
    """The table that knows the last ng letters without marks and the marks read with the last nm of them (ng >= 3, ng >= nm >= 2)."""
    assert ng >= 3 and 2 <= nm <= ng
    n = 16 ** ng * 4 ** nm
    k = np.arange(n, dtype=np.int64)
    G, M = k % 16 ** ng, k // 16 ** ng                      # base 16 and base 4, the newest digit last
    e = np.arange(64)
    tab = ((G[:, None] * 16 + (e & 15)) % 16 ** ng + ((M[:, None] * 4 + (e >> 4)) % 4 ** nm) * 16 ** ng).astype(np.int32)
    last = sum(((G // 16 ** j) % 16 | ((M // 4 ** j) % 4 << 4 if j < 2 else 0)) << (6 * j) for j in range(3))
    fl = sum(FLIP64[(G // 16 ** j) % 16].astype(np.int64) * 16 ** j for j in range(ng)) + 16 ** ng * sum((FLIP64[((M // 4 ** j) % 4) << 4] >> 4).astype(np.int64) * 4 ** j for j in range(nm))
    return dict(tab=tab, last=last.astype(np.int32), flip=fl)


FLIP64 = np.array([((e & 5) << 1) | ((e >> 1) & 5) | ((e >> 5) & 1) << 4 | ((e >> 4) & 1) << 5 for e in range(64)])


def flip_map(tab):
    """the state of every state's word upside down (-1: not reached from the start); the table must have this symmetry"""
    from strip_marked import iso
    m = iso(tab, tab, FLIP64)
    ok = m >= 0
    assert (m[m[ok]] == np.flatnonzero(ok)).all()
    return m


def reduce(T, used):
    """the table on the states that a graph used (OUT.used) and their flips; steps to the others reject.  The graph stays the same."""
    used = used.astype(bool).copy()
    used[0] = True
    m = T['flip'] if 'flip' in T else flip_map(T['tab'])
    used[m[used]] = True                                     # the state of the word upside down: a row pair is the top pair of one strip and the bottom pair of the next
    new = np.where(used, np.cumsum(used) - 1, -1)
    t = T['tab'][used]
    return {**{f: x[used] for f, x in T.items() if f not in ('tab', 'flip')}, 'tab': np.where(t >= 0, new[np.maximum(t, 0)], -1).astype(np.int32)}


def save(T, path, **more):
    np.savez(path + '.tmp.npz', **T, **more)
    os.replace(path + '.tmp.npz', path)


def check(T):
    """last is what the table's own steps say."""
    tab, last = T['tab'], T['last'].astype(np.int64)
    ok, sil = tab >= 0, (last >> 20 & 1) == 1                # bit 20: a state with silent steps (csrc/marked_orbits.c)
    e = np.arange(64)
    want = np.where(sil[:, None] & (e >= 16), last[:, None] & KEEP, step_last(last[:, None], e))
    assert ((last[np.maximum(tab, 0)] & KEEP) == want)[ok].all(), 'last does not fit the table'
    assert not ok[sil][:, [i for i in range(16, 64) if i not in (48, 51, 60)]].any(), 'a state with silent steps reads a marked letter'


def window_bits(sector):
    """262144 bytes, 1 for the windows of the set, by the letters of the three columns."""
    from strip_time_lp import windows
    ok = windows('all')[0].ravel()
    if sector != 'all':
        from gol_density import pairwin
        q = np.load(sector).astype(np.int64)
        let = [sum((((q >> pairwin.bit_index(i, r, t)) & 1) << ((r + 1) + 3 * t)) for r in (-1, 0, 1) for t in (0, 1)) for i in (-1, 0, 1)]
        s = np.zeros(1 << 18, dtype=bool)
        s[(let[0] << 12) | (let[1] << 6) | let[2]] = True
        assert ok[s].all()
        ok = s
    return ok


def binary(name='marked_orbits'):
    exe, src = os.path.join(ROOT, 'bin', name), os.path.join(ROOT, 'csrc', name + '.c')
    if not os.path.exists(exe) or os.path.getmtime(exe) < max(os.path.getmtime(x) for x in [src] + [os.path.join(ROOT, 'csrc', y) for y in re.findall(r'^#include "(\w+\.c)"', open(src).read(), re.M)]):
        subprocess.run(['gcc', '-O3', '-march=x86-64-v3', '-fopenmp', '-o', f'{exe}.{os.getpid()}', src], check=True)
        os.replace(f'{exe}.{os.getpid()}', exe)
    return exe


def shared(name):
    """csrc/NAME.c as a library for ctypes"""
    import ctypes
    so, src = os.path.join(ROOT, 'bin', f'lib{name}.so'), os.path.join(ROOT, 'csrc', name + '.c')
    if not os.path.exists(so) or os.path.getmtime(so) < os.path.getmtime(src):
        subprocess.run(['gcc', '-O3', '-march=x86-64-v3', '-ffp-contract=off', '-fopenmp', '-shared', '-fPIC', '-o', f'{so}.{os.getpid()}', src, '-lm'], check=True)
        os.replace(f'{so}.{os.getpid()}', so)
    return ctypes.CDLL(so)


def build(T, wl, out, log2cap=26, count=False):
    check(T)
    wl.astype(np.uint8).tofile(out + '.wl')
    with open(out + '.tab', 'wb') as f:
        np.array([len(T['tab'])], dtype=np.int32).tofile(f)
        T['tab'].astype(np.int32).tofile(f)
    T['last'].astype(np.int32).tofile(out + '.last')
    r = subprocess.run([binary(), out + '.wl', out + '.tab', out + '.last', out, str(log2cap)] + ['count'] * count, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(r.stdout, end='', flush=True)
    r.check_returncode()


def prune(graph, out):
    """the graph without the rows that no oscillator reads (csrc/marked_prune.c), with the same table; env BLOCKS: a file of 2^27 bits by letters << 9 | marks, only these blocks may be read
    (e.g. those without a mark: what the table is worth on patterns of period 2)"""
    r = subprocess.run([binary('marked_prune'), graph, out] + ([os.environ['BLOCKS']] if os.environ.get('BLOCKS') else []), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(r.stdout, end='', flush=True)
    r.check_returncode()
    for e in ('tab', 'last', 'wl', 'table.npz'):
        if os.path.exists(f'{graph}.{e}') and not os.path.exists(f'{out}.{e}'):
            os.symlink(os.path.abspath(f'{graph}.{e}'), f'{out}.{e}')


def build_pruned(T, wl, out, log2cap=26):
    """build() and prune() in one program (csrc/marked_build.c): the same files in less than half the time, none in between"""
    if os.environ.get('BLOCKS'):
        build(T, wl, out + 'u', log2cap)
        prune(out + 'u', out)
        for e in ('c', 'dst', 'key', 'deg', 'blk'):
            os.remove(f'{out}u.{e}')
        return
    check(T)
    for e in ('wl', 'tab', 'last'):                          # of an earlier start these may be links to the files of another graph
        if os.path.islink(f'{out}.{e}'):
            os.remove(f'{out}.{e}')
    wl.astype(np.uint8).tofile(out + '.wl')
    with open(out + '.tab', 'wb') as f:
        np.array([len(T['tab'])], dtype=np.int32).tofile(f)
        T['tab'].astype(np.int32).tofile(f)
    T['last'].astype(np.int32).tofile(out + '.last')
    r = subprocess.run([binary('marked_build'), out + '.wl', out + '.tab', out + '.last', out, str(log2cap)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(r.stdout, end='', flush=True)
    r.check_returncode()


def load(out):
    rd = lambda e, dt: np.fromfile(f'{out}.{e}', dtype=dt)   # noqa: E731
    return dict(key=rd('key', np.uint64), deg=rd('deg', np.uint16), c=rd('c', np.uint8), dst=rd('dst', np.int32), blk=rd('blk', np.uint32))


def view(out):
    """as load, but the two large arrays (5 bytes a row) stay in the file: for programs that look at few rows"""
    rd, at = (lambda e, dt: np.fromfile(f'{out}.{e}', dtype=dt)), (lambda e, dt: np.memmap(f'{out}.{e}', dtype=dt, mode='r'))      # noqa: E731
    return dict(key=rd('key', np.uint64), deg=rd('deg', np.uint16), c=at('c', np.uint8), dst=at('dst', np.int32), blk=rd('blk', np.uint32))


def pick(a, at):
    """a[at] for a large array that view() left in its file: read by pieces in parallel (csrc/marked_carry.c), not page by page"""
    if not isinstance(a, np.memmap) or a.offset or os.path.getsize(a.filename) != a.nbytes or not len(at):
        return a[at]
    import ctypes
    p, at = (lambda x: x.ctypes.data_as(ctypes.c_void_p)), np.ascontiguousarray(at, dtype=np.int64)
    if (np.diff(at) < 0).any():
        at, i = np.unique(at, return_inverse=True)
        return pick(a, at)[i.ravel()]
    x = np.empty(len(at), dtype=a.dtype)
    r = shared('marked_carry').gather(os.fsencode(a.filename), ctypes.c_int64(a.itemsize), ctypes.c_int64(len(at)), p(at), p(x))
    assert r == 0, f'{a.filename}: places outside the file, or it cannot be read ({r})'
    return x


def multipliers(Z):
    """(places, values) of the rows with a multiplier in a saved point: 'mu_at', 'mu_val' (since 2026-12-28; under 1 % of the rows have one) or 'mu', one number a row"""
    if 'mu_at' in Z:
        return Z['mu_at'], Z['mu_val']
    mu = Z['mu']
    e = np.flatnonzero(mu > 0)
    return e, mu[e]


def per_row(Z, n):
    """the multipliers as one number a row"""
    mu = np.zeros(n, dtype=np.float32)
    e, m = multipliers(Z)
    mu[e] = m
    return mu


def write_lists(path, at, val):
    """the multipliers as csrc/marked_defect.c reads them fastest: PATH.at (int64, rising) and PATH.val (float32), those over 0"""
    at, val = np.asarray(at, dtype=np.int64), np.asarray(val, dtype=np.float32)
    at[val > 0].tofile(path + '.at')
    val[val > 0].tofile(path + '.val')


def write_rows(path, n, at, val):
    """n float32, `val` at the places `at` and 0 elsewhere (a file with holes), as csrc/marked_defect.c reads them"""
    with open(path, 'wb') as f:
        f.truncate(4 * n)
    if len(at):
        x = np.memmap(path, dtype=np.float32, mode='r+')
        x[at] = val
        x.flush()


if __name__ == '__main__':
    wl = window_bits(sys.argv[1])
    T = local(int(sys.argv[2]), int(sys.argv[3]))
    print(f'{int(wl.sum())} windows, {len(T["tab"])} states', flush=True)
    cap = int(os.environ.get('LOG2CAP', '26'))
    build(T, wl, sys.argv[4], cap, len(sys.argv) > 5)
    if len(sys.argv) == 5:
        n = load(sys.argv[4])
        R = reduce(T, np.fromfile(sys.argv[4] + '.used', dtype=np.uint8))
        build(R, wl, sys.argv[4], cap)
        m = load(sys.argv[4])
        assert len(m['c']) == len(n['c']) and np.array_equal(np.sort(m['blk']), np.sort(n['blk'])), 'the reduced table has another graph'
        print(f'{len(R["tab"])} states used', flush=True)

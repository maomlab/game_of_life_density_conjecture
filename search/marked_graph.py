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
    if os.environ.get('NODST') == '1' and os.path.exists(out + '.dst'):      # of an earlier start that was cut off: it would be read with the new rows
        os.remove(out + '.dst')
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


def plain(d):
    """targets without the sign bit, which may mark the first row of a vertex; those without a sign (Targets, from 2^31 vertices on they need all 32 bits) have no such mark"""
    return d if d.dtype == np.uint32 else d & 0x7FFFFFFF


class Targets:
    """stands for the array of the targets of all rows of a graph that has no .dst file (build with NODST=1): t[places] or t[a:b] works them out from the sources, the bytes of the rows and the table
    (csrc/marked_target.h), 1e8 a second on four cores.  1 byte a row is left of 5, in main memory and on the disk (2026-12-30, ROADMAP 4f)"""
    def __init__(self, out, key, deg, blk, c, first=None):
        import ctypes
        self.dtype = np.dtype(np.uint32 if len(key) >= 1 << 31 or os.environ.get('VID32', '0') == '1' else np.int32)
        self.key, self.blk, self.c = (np.ascontiguousarray(a, dtype=t) for a, t in ((key, np.uint64), (blk, np.uint32), (c, np.uint8))) if not isinstance(c, np.memmap) else (key, blk, c)
        self.first = np.concatenate([[0], np.cumsum(deg, dtype=np.int64)]) if first is None else first
        self.lib, p = shared('marked_targets'), lambda a: ctypes.c_void_p(a.ctypes.data)
        self.lib.targets_of.restype = self.lib.targets_all.restype = ctypes.c_int64
        tab = np.memmap(out + '.tab', dtype=np.int32, mode='r')
        self.K, self.small = int(tab[0]), small_tables()
        self.tab, self.run = np.array(tab[1:]), np.empty((16 * self.K, 2), dtype=np.uint32)
        bad = self.lib.target_runs(ctypes.c_int64(len(key)), p(self.key), ctypes.c_int64(self.K), p(self.run))
        assert bad == 0, f'the vertices of {out} are not in the order of their keys ({bad})'

        class Tg(ctypes.Structure):
            _fields_ = [(f, ctypes.c_void_p) for f in ('key', 'blk', 'q', 'tab', 'run', 'top', 'bot', 'flip', 'own')]
        self.Tg, self.tg, self.p = Tg, Tg(p(self.key), p(self.blk), None, p(self.tab), p(self.run), *map(p, self.small)), p

    def __len__(self):
        return int(self.first[-1])

    @property
    def shape(self):
        return (len(self),)

    def __getitem__(self, e):
        import ctypes
        i64 = ctypes.c_int64
        if isinstance(e, slice):
            a, b, step = e.indices(len(self))
            assert step == 1
            v0, v1 = (int(np.searchsorted(self.first, x, side=s)) - o for x, s, o in ((a, 'right', 1), (max(a, b), 'left', 0)))
            out, c = np.empty(int(self.first[v1] - self.first[v0]), dtype=np.int32), np.ascontiguousarray(self.c[self.first[v0]:self.first[v1]])
            miss = self.lib.targets_all(ctypes.byref(self.tg), i64(v0), i64(v1), self.p(self.first), ctypes.c_void_p(c.ctypes.data - int(self.first[v0])), self.p(out))
            out = out[a - self.first[v0]:max(a, b) - self.first[v0]]
        else:
            e = np.ascontiguousarray(e, dtype=np.int64)
            v, by, out = np.ascontiguousarray(np.searchsorted(self.first, e, side='right') - 1), np.ascontiguousarray(pick(self.c, e)), np.empty(len(e), dtype=np.int32)
            miss = self.lib.targets_of(ctypes.byref(self.tg), i64(len(e)), self.p(v), self.p(by), self.p(out))
        assert miss == 0, f'{miss} rows lead to no vertex'
        return out.view(self.dtype)


def small_tables():
    """what csrc/marked_target.h looks up: letter of a column -> that of its top pair, of its bottom pair (read upside down), its flip; window (a, b, c) -> mark of its middle cell"""
    import strip_sym as SY
    from gol_density import strips as S
    top, bot = S._topbot()
    f3 = lambda x: (x & 1) << 2 | x & 2 | x >> 2 & 1         # noqa: E731
    w, n = np.arange(1 << 18), np.array([bin(i).count('1') for i in range(64)])
    a, m, r = w >> 12, w >> 6 & 63, w & 63
    n, y = n[a >> 3] + n[r >> 3] + n[m >> 3 & 5], m >> 4 & 1
    return [np.array(x, dtype=np.uint8) for x in (top, [SY.flip_pair(int(g)) for g in bot], [f3(d & 7) | f3(d >> 3) << 3 for d in range(64)], ((n == 3) | ((y == 1) & (n == 2))) ^ (m >> 1 & 1 == 1))]


def with_targets(out, ed, whole):
    if os.path.exists(out + '.dst'):
        ed['dst'] = np.fromfile(out + '.dst', dtype=np.int32) if whole else np.memmap(out + '.dst', dtype=np.int32, mode='r')
    else:
        t = Targets(out, ed['key'], ed['deg'], ed['blk'], ed['c'])
        ed['dst'] = t[:] if whole else t
    return ed


def load(out):
    rd = lambda e, dt: np.fromfile(f'{out}.{e}', dtype=dt)   # noqa: E731
    return with_targets(out, dict(key=rd('key', np.uint64), deg=rd('deg', np.uint16), c=rd('c', np.uint8), blk=rd('blk', np.uint32)), True)


def view(out):
    """as load, but the two large arrays (5 bytes a row) stay in the file: for programs that look at few rows"""
    rd, at = (lambda e, dt: np.fromfile(f'{out}.{e}', dtype=dt)), (lambda e, dt: np.memmap(f'{out}.{e}', dtype=dt, mode='r'))      # noqa: E731
    return with_targets(out, dict(key=rd('key', np.uint64), deg=rd('deg', np.uint16), c=at('c', np.uint8), blk=rd('blk', np.uint32)), False)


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

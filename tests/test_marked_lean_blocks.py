"""The blocks of the fast Lean check (GolDensity/StripBlocks.lean, csrc/marked_blocks.c), read back, hold exactly the rows of the tables that csrc/marked_lean.c writes: every step of every vertex
has its target in the list of its letter, turned round where the list says so, and no list holds a target without a step.  About a minute.
Needs the work files of a finished export: env MARKED_LEAN_WORK=PREFIX, e.g. runs/lean-ties/nd90/w on scratch."""
import os
import struct
import subprocess

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WORK = os.environ.get('MARKED_LEAN_WORK', '/scratch/maom_root/maom/maom/gol-density/runs/lean-ties/nd90/w')
EXE = [os.path.join(ROOT, 'bin', x) for x in ('marked_lean', 'marked_blocks')]
C = np.arange(512)
TOP, BOT = (C & 3) | (C >> 3 & 3) << 2 | (C >> 6 & 3) << 4, (C >> 2 & 1) | (C >> 1 & 1) << 1 | (C >> 5 & 1) << 2 | (C >> 4 & 1) << 3 | (C >> 8 & 1) << 4 | (C >> 7 & 1) << 5
skip = pytest.mark.skipif(not os.path.exists(WORK + '.ltab') or not all(map(os.path.exists, EXE)), reason='no finished export here')


@pytest.fixture(scope='module')
def work(tmp_path_factory):
    """the export of WORK with its states numbered by class, with the tables of the rows"""
    d = tmp_path_factory.mktemp('blocks')
    rd = lambda e, t: np.fromfile(f'{WORK}.{e}', dtype=t)      # noqa: E731
    tab, kind, inf, phi = rd('ltab', np.int32)[1:].reshape(-1, 64), rd('lkind', np.uint8), rd('linf', np.int32), rd('lphi', np.int64).reshape(-1, 64)
    short, cls = np.isin(kind, [2, 3, 4, 5]), (inf.astype(np.int64) >> 6) << 9 | (inf & 63) << 3 | kind
    o = np.lexsort([np.arange(len(tab)), cls, ~short, np.arange(len(tab)) > 0])
    new = np.empty(len(tab), dtype=np.int32)
    new[o] = np.arange(len(tab))
    np.concatenate([[len(tab)], np.where(tab >= 0, new[np.maximum(tab, 0)], -1)[o].ravel()]).astype(np.int32).tofile(d / 'w.ltab')
    kind[o].tofile(d / 'w.lkind'), inf[o].tofile(d / 'w.linf'), phi[o].tofile(d / 'w.lphi')
    for e in ('lgt', 'lpay', 'lqt', 'lwm'):
        os.symlink(f'{WORK}.{e}', d / f'w.{e}')
    subprocess.run([EXE[0], str(d / 'w'), '24', '3000'], check=True, env={k: v for k, v in os.environ.items() if k not in ('ROWS', 'FRONT')})
    return d


def blocks_of(path):
    """the lists of blocks of a data file, as `load_blocks` reads them (GolDensity/StripLoad.lean): name, [(the 15 fields, [(u, [numbers])])]"""
    b, i, out = path.read_bytes(), 0, []

    def word():
        nonlocal i
        i += 8
        return struct.unpack_from('<Q', b, i - 8)[0]

    def number():
        nonlocal i
        n = word()
        assert n % 8 == 0
        i += n
        return int.from_bytes(b[i - n:i], 'little')
    while i < len(b):
        n = word()
        name, i = b[i:i + n].decode(), i + (n + 7) // 8 * 8
        out.append((name, [([number() for _ in range(15)], [(number(), [number() for _ in range(word())]) for _ in range(word())]) for _ in range(word())]))
    assert i == len(b)
    return out


def field(x, i, w):
    return x >> i * w & (1 << w) - 1


@skip
@pytest.mark.parametrize('front', [False, True])
def test_the_blocks_hold_the_rows(work, front):
    w, rd = str(work / 'w'), lambda e, t: np.fromfile(work / f'w.{e}', dtype=t)
    env = {k: v for k, v in os.environ.items() if k != 'FRONT'}
    subprocess.run([EXE[1], w, 'order', '1e6'], check=True, env={**env, 'FRONT': '1'} if front else env)
    k0, h0, f0 = rd('vkey', np.uint64), rd('vh', np.int64), rd('vfst', np.uint32)
    key, h, f, blk, mod = rd('bkey', np.uint64), rd('bh', np.int64), rd('bfst', np.uint32), rd('bblk', np.uint64).astype(np.int64), rd('bmod', np.uint64).astype(np.int64)
    n, nf = rd('bnum', np.int64)
    old = np.searchsorted(k0, key)
    assert len(key) == n + nf and n == len(k0) and (k0[old] == key).all() and (h0[old] == h).all()
    assert len(np.unique(old[nf:nf + n])) == n and (nf > 0) == front and (not front or f.max() < nf)
    has = np.unpackbits(rd('lwm', np.uint64).view(np.uint8), bitorder='little').astype(bool)
    assert (key[f.reshape(-1, 64)[has]] == k0[f0.reshape(-1, 64)[has]]).all()
    assert blk[0] == 0 and blk[-1] == len(key) and (np.diff(blk) > 0).all() and mod[0] == 0 and mod[-1] == len(blk) - 1
    deg = rd('vdeg', np.uint16).astype(np.int64)
    at, edge, sil = np.concatenate([[0], np.cumsum(deg)]), rd('vedge', np.uint64), rd('vsil', np.uint32).reshape(-1, 4)
    tab, kind = rd('ltab', np.int32)[1:].reshape(-1, 64), rd('lkind', np.uint8)
    big = int(np.searchsorted(mod, np.argmax(np.diff(blk)), side='right')) - 1            # the module with the largest block
    for m in {0, big, len(mod) // 2, len(mod) - 2}:
        subprocess.run([EXE[1], w, 'blocks', 'T', str(work), str(m), str(m + 1), '64'], check=True)
        text = (work / f'StripTV{m}.lean').read_text()
        assert f'BUpTo T TX {blk[mod[m]]}) : MPack.BUpTo T TX {blk[mod[m + 1]]} :=' in text
        parts = blocks_of(work / f'StripTV{m}.bin')
        assert [x for x, _ in parts] == [f'T_B{m}_{i}' for i in range(len(parts))] and all(f' {x} ' in text for x, _ in parts) and f'load_blocks "StripTV{m}.bin"' in text
        found = [x for _, y in parts for x in y]
        starts = blk[mod[m]] + np.concatenate([[0], np.cumsum([x[0][0] for x in found])])
        assert starts[-1] == blk[mod[m + 1]] and set(blk[mod[m]:mod[m + 1]]) <= set(starts)      # a large block may be cut
        at_part = np.cumsum([0] + [len(y) for _, y in parts])
        assert all(f'bAll TX {x} {starts[at_part[i]]} =' in text for i, (x, _) in enumerate(parts))
        for b, r in enumerate(found):
            (ns, na, nb, S, SB, A, B, s, z0, z1, z2, z3, mq, q, cs), tail = r
            lo = int(starts[b])
            assert S >= nb and cs >> 32 * q == 0
            targets = [field(cs, i, 32) for i in range(q)]
            a, c = np.array([field(A, i, 24) for i in range(na)]), np.array([field(B, i, 24) for i in range(nb)])
            at_ = np.array([field(s, i, 16) for i in range(ns + 1)])
            assert at_[-1] == na * S and (np.diff(at_) > 0).all() and (at_[:-1] % S < nb).all()
            pa, pb = a[at_[:-1] // S], c[at_[:-1] % S]
            assert ((pa.astype(np.uint64) << np.uint64(25) | pb.astype(np.uint64)) == key[lo:lo + ns]).all()
            lists = {}
            for u, ls in tail:
                for z in ls:
                    x, k = z & 4095, z >> 12 & 4095
                    assert BOT[x] == u and x not in lists and z >> 24 + 20 * k == 0 and mq >> (x >> 6) & 1
                    lists[x] = [field(z >> 24, i, 20) for i in range(k)]
            for i, z in enumerate((z0, z1, z2, z3)):
                assert z & 4095 == 0
                lists[-1 - i] = [field(z >> 24, j, 20) for j in range(z >> 12 & 4095)]
            hit = {x: set() for x in lists}
            for i in range(ns):
                v = old[lo + i]
                steps = [(int(e) & 4095, int(e) >> 12) for e in edge[at[v]:at[v + 1]]] + [(-1 - j, int(sil[v, j])) for j in range(4) if kind[(pa, pa, pb, pb)[j][i]] in ((2, 3) if j % 2 == 0 else (2,))]
                for x, t in steps:
                    if x >= 0:
                        p, r_ = tab[pa[i], TOP[x]], tab[pb[i], BOT[x]]
                    else:
                        side, letter = pa[i] if x >= -2 else pb[i], 0
                        letter = 48 if kind[side] == 3 else (51, 60)[(-1 - x) % 2]
                        p, r_ = (tab[side, letter], pb[i]) if x >= -2 else (pa[i], tab[side, letter])
                    good = [y for y in lists[x] if y >> 19 == int(p > r_) and key[targets[y & 524287]] == k0[t]]
                    assert len(good) == 1, (b, i, x)
                    hit[x].add(good[0])
            assert all(hit[x] == set(lists[x]) for x in lists), b

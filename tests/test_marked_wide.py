"""Vertex numbers of 32 bits without a sign (csrc/marked_wide.cu): the passes over all rows with every number raised by more than 2^31 and the arrays addressed as if they began that much earlier, against
the kernels for 31 bits."""
import ctypes
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]
torch = pytest.importorskip('torch')
from test_marked_strips import gpu, problem, window_set   # noqa: E402, F401
from test_marked_work import setup, some_point   # noqa: E402


@gpu
@pytest.mark.parametrize('name', ['words', 'drop'])
@pytest.mark.parametrize('off', [0, (1 << 31) - 77, (1 << 31) + 12345, 4200000000])
def test_numbers_above_31_bits(problem, name, off, tmp_path):   # noqa: F811
    import marked_lp as ML
    MW, MG, T, g, F = setup(problem, name, tmp_path)
    y, pt = some_point(MW, F, ML.MarkedOp(MG.load(g), T, verbose=False, whole=True))
    lib, old = MW.list_library(True), MW.list_library()
    H, unit, P, G = F.fixed(pt)
    at = lambda a: ctypes.c_void_p(a.data_ptr() - a.element_size() * off)      # noqa: E731
    p, f, z = (lambda a: ctypes.c_void_p(a.data_ptr())), ctypes.c_float(MW.STAYS), ctypes.c_void_p(None)      # noqa: E731
    alive = torch.as_tensor(np.random.default_rng(5).random(F.nv) < 0.9, device=F.dev)
    low = (torch.as_tensor(F.key.view(np.int64), device=F.dev) & 0x1FFFFFF).int()
    lz = MG.Targets(g, F.key, F.deg, F.blk, F.c.numpy(), F.first)
    small, tab, run = ([torch.as_tensor(x, device=F.dev) for x in a] for a in (lz.small, (lz.tab,), ((lz.run.astype(np.int64) + off).astype(np.uint32).view(np.int32),)))
    raised = lambda a: ((a.long() & 0xFFFFFFFF) + off).to(torch.int64).cpu().numpy().astype(np.uint32)      # noqa: E731
    some = 0
    for q, rows, c, d in F.through():
        v, w, e0, e1, vt = q
        n, tiles = e1 - e0, (e1 - e0 + 255) // 256
        # the targets, worked out from sources counted from the first of the piece
        key, blk = torch.as_tensor(F.key[v:w].view(np.int64), device=F.dev), torch.as_tensor(F.blk[v:w].view(np.int32), device=F.dev)
        dst, miss = torch.repeat_interleave(torch.as_tensor(F.deg[v:w].astype(np.int32), device=F.dev)).int(), torch.zeros(1, dtype=torch.int32, device=F.dev)
        tg = lz.Tg(p(key), p(blk), at(low), p(tab[0]), p(run[0]), *map(p, small))
        assert lib.targets_fill(ctypes.byref(tg), ctypes.c_int64(n), p(c), p(dst), p(miss)) == 0 and int(miss) == 0
        assert np.array_equal(dst.cpu().numpy().view(np.uint32), raised(d & 0x7FFFFFFF))
        # the three passes
        new = ML.Rows.from_buffer_copy(rows)
        wt, first = torch.as_tensor((np.asarray(vt, dtype=np.int64) + off).astype(np.uint32).view(np.int32), device=F.dev), F.flags(q)
        kd = torch.as_tensor(F.key.view(np.int64), device=F.dev)
        new.key, new.pre, new.dst, new.vt = at(kd).value, at(F.pd).value if F.pd is not None else rows.pre - 4 * off, dst.data_ptr(), wt.data_ptr()
        cuts = torch.tensor(F.CUTS, dtype=torch.float32, device=F.dev)
        got = []
        for L, R, a, more in ((old, rows, lambda x: p(x), ()), (lib, new, at, (p(first),))):
            up, hist, top = torch.zeros(F.nv, dtype=torch.float32, device=F.dev), torch.zeros(len(F.CUTS), dtype=torch.int64, device=F.dev), torch.full((tiles,), -1e30, dtype=torch.float32, device=F.dev)
            how, u = MW.Near(0, z, z, z, p(cuts), len(F.CUTS)), ctypes.c_double(unit)
            assert L.slim_pass(0, ctypes.byref(R), ctypes.byref(how), f, a(H), u, p(P), p(G), a(up), z, z, z, p(hist), p(top), *more) == 0
            out, inn, num = torch.zeros_like(alive), torch.zeros_like(alive), torch.zeros(tiles, dtype=torch.int32, device=F.dev)
            how = MW.Near(1.0, z, z, a(alive), z, 0)
            assert L.slim_pass(1, ctypes.byref(R), ctypes.byref(how), f, a(H), u, p(P), p(G), a(up), a(out), a(inn), p(num), z, z, *more) == 0
            pos = torch.cumsum(num, 0, dtype=torch.int64)
            m, pos = int(pos[-1]), pos - num
            k, x, t = (torch.zeros(m, dtype=torch.int32, device=F.dev) for _ in range(3))
            sl = torch.zeros(m, dtype=torch.float32, device=F.dev)
            assert L.slim_take(ctypes.byref(R), ctypes.byref(how), f, a(H), u, p(P), p(G), a(up), p(pos), p(k), p(x), p(t), p(sl), *more) == 0
            o2, i2, words, count = torch.zeros_like(alive), torch.zeros_like(alive), torch.zeros((m + 31) // 32, dtype=torch.int32, device=F.dev), torch.zeros(1, dtype=torch.int64, device=F.dev)
            assert L.list_trim(ctypes.c_int64(m), p(x), p(t), p(sl), ctypes.c_float(0.5), a(out), a(o2), a(i2), z, p(count)) == 0
            assert L.list_trim(ctypes.c_int64(m), p(x), p(t), p(sl), ctypes.c_float(0.5), a(out), z, z, p(words), p(count)) == 0
            shift = raised if L is old else (lambda b: b.cpu().numpy().view(np.uint32))
            got.append([b.cpu().numpy() for b in (up, hist, top, out, inn, num, k, sl, o2, i2, words, count)] + [shift(x), shift(t)])
            some += m
        assert all(np.array_equal(a, b) for a, b in zip(*got))
    assert some > 1000
    F.slim_done((H, unit, P, G))

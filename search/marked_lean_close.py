"""A marked certificate for the Lean form: weights for the blocks that the independent checker leaves out (2026-12-28, ROADMAP L.4).

A block of which some image is on no infinite path of the step graph is in no oscillator; search/marked_check.py takes such blocks out, round after round.  The tests of GolDensity/StripMarkedPack.lean
know nothing of paths: every step needs its inequality.  But f only has to sum to 0 over the images of a block.  So in an orbit of blocks that goes in round r the images that are read then get
-M[r] times the number of the others, and the others +M[r] times the number of those read.  A step with a positive weight of round r is on no cycle of the graph of that round, so every cycle of the
whole graph that has one also has a step of an earlier round, which costs M[r'] with r' < r.  With M[0] >> M[1] >> ... no cycle is positive, and potentials exist.  Whether they do is seen by the
exporter (csrc/marked_lean.c finds them or not); nothing here has to be believed.

The new f has no image left open, so the exporter can count in units of 1 / D instead of 1 / (840 D): SCALE=1.

usage: LOST=x.lost bin/marked_check WORK LOG2CAP 0          (WORK: the files that search/marked_check.py wrote)
       (or GRAPH.gone: the same list from the pruning of the graph, csrc/marked_build.c, which costs nothing; 2026-12-31)
       marked_lean_close.py CERT.exact.npz x.lost|GRAPH.gone OUT.npz          env M='2048 32 1' (one number a round)"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_check as MC                  # noqa: E402


def act(g, b):
    return g[b & 511] | g[(b >> 9) & 511] << 9 | g[b >> 18] << 18


def close(blocks, rounds, M, D):
    """(blocks, f) for the orbits of the lost blocks; f in units of 1 / D"""
    im = np.stack([act(g, blocks) for g in MC.D4])
    orbits, first = np.unique(im.min(axis=0), return_index=True)
    r = rounds[first]
    all_ = np.stack([act(g, orbits) for g in MC.D4])
    size = 1 + (np.diff(np.sort(all_, axis=0), axis=0) > 0).sum(axis=0)
    at = np.full(1 << 27, -1, dtype=np.int8)
    at[blocks] = rounds
    read = at[all_] >= 0
    assert (np.where(read, at[all_], r) == r).all(), 'an orbit that goes in two rounds'
    k = read.sum(axis=0) * size // 8                         # different images that are read: every one is met 8 / size times
    assert (read.sum(axis=0) * size % 8 == 0).all() and (k < size).all() and (k > 0).all()
    m = np.asarray(M, dtype=np.int64)[r] * D
    f = np.where(read, -m * (size - k), m * k)
    b, i = np.unique(all_.ravel(), return_index=True)
    return b, f.ravel()[i]


def read_list(path):
    """block | round << 27, the blocks numbered as search/marked_check.py does"""
    x = np.fromfile(path, dtype=np.uint32)
    return np.sort(MC.block_of((x & 0x7FFFFFF).astype(np.int64)).astype(np.uint32) | x >> 27 << 27) if path.endswith('.gone') else x


def main():
    cert, lost, out = sys.argv[1:4]
    Z, x = dict(np.load(cert)), read_list(lost)
    rounds = int((x >> 27).max(initial=0)) + 1               # weights that gave potentials: two rounds (all windows); five to seven (53 660 to 70 074 windows, 2026-12-30)
    M = [int(v) for v in os.environ.get('M', '2048 32 1' if rounds <= 3 else '131072 16384 2048 256 32 6 1 1').split()]
    b, f = close((x & 0x7FFFFFF).astype(np.int64), (x >> 27).astype(np.int8), M, int(Z['D']))
    Z['more'], Z['more_f'] = b, f
    np.savez(out + '.tmp.npz', **Z)
    os.replace(out + '.tmp.npz', out)
    print(f'{len(x)} blocks taken out in {int((x >> 27).max()) + 1} rounds ({np.bincount(x >> 27).tolist()}); weights for {len(b)} blocks, at most {np.abs(f).max() / int(Z["D"]):.0f}')


if __name__ == '__main__':
    main()

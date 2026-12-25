"""The live-suffix cascade (2026-12-24; [SG] N.1, paper/period2_10_sea_gas_roadmap sec:suffix, prop:suffix).

The cascade (search/strip_cascade_skel.py) restarts a component at the current letter when its run leaves the
extension language L_j, and forgets everything.  Here a dying run falls back to the longest suffix that is still
live, as in the automata of Knuth-Morris-Pratt and Aho-Corasick.  The state is the chain of threads: for every
suffix v of the word read so far, the vector (residual of v in L_1, ..., residual of v in L_d) (-1 where v is not
in L_j); suffixes with equal vectors are one thread (equal vectors are contiguous, because residuals of suffixes
form a chain under inclusion), and a suffix not in L_1 is dropped.  Deterministic and total (the empty suffix is
always there), a function of the word alone, so sound on every window set.

cap = r keeps at most r threads: the oldest live thread of every depth (the mains; at most d of them) always, then
the oldest of the others, up to r in all.  A dropped thread is lost until the suffix is started again, so the
capped automaton is still deterministic and total; cap = 0: no cap.

    python3 search/strip_suffix_skel.py DEPTH [CAP]     counts the states reached by strips of BASE_CLASSES
"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


class Chain:
    """The thread chain over the joint up x down extension automata of depths 1..d."""

    def __init__(self, Wsk, depth, cap=0):
        self.d, self.cap = depth, cap
        self.TU = [S.skeleton_table(S.extension_skeleton(Wsk, j, 'up')).tolist() for j in range(1, depth + 1)]
        self.TD = [S.skeleton_table(S.extension_skeleton(Wsk, j, 'down')).tolist() for j in range(1, depth + 1)]
        self.pid = [dict() for _ in range(depth)]
        self.pairs = [[] for _ in range(depth)]
        self.vid, self.vecs, self.vrow = {}, [], []         # thread vectors
        self.zero = self._vec(tuple(self._pair(j, 0, 0) for j in range(depth)))

    def _pair(self, j, u, d):
        k = (u, d)
        i = self.pid[j].get(k)
        if i is None:
            i = self.pid[j][k] = len(self.pairs[j])
            self.pairs[j].append(k)
        return i

    def _vec(self, v):
        i = self.vid.get(v)
        if i is None:
            i = self.vid[v] = len(self.vecs)
            self.vecs.append(v)
            self.vrow.append(None)
        return i

    def vstep(self, i, g):
        """The thread vector after the letter g, or -1 when it leaves L_1."""
        r = self.vrow[i]
        if r is None:
            v = self.vecs[i]
            r = []
            for h in range(16):
                n, dead = [], False
                for j in range(self.d):
                    if dead or v[j] < 0:
                        n.append(-1)
                        dead = True
                        continue
                    u, dn = self.pairs[j][v[j]]
                    a, b = self.TU[j][u][h], self.TD[j][dn][h]
                    if a < 0 or b < 0:
                        n.append(-1)
                        dead = True
                    else:
                        n.append(self._pair(j, a, b))
                r.append(-1 if n[0] < 0 else self._vec(tuple(n)))
            self.vrow[i] = r
        return r[g]

    def live(self, i):
        v = self.vecs[i]
        return sum(1 for x in v if x >= 0)

    def step(self, s, g):
        out = []
        for i in s + (self.zero,):
            n = self.vstep(i, g)
            if n >= 0 and (not out or out[-1] != n):
                out.append(n)
        if self.cap and len(out) > self.cap:
            keep, dep = [], 0
            for x, i in enumerate(out):          # the oldest live thread of every depth
                if self.live(i) > dep:
                    keep.append(x)
                    dep = self.live(i)
            for x in range(len(out)):
                if len(keep) >= self.cap:
                    break
                if x not in keep:
                    keep.append(x)
            out = [out[x] for x in sorted(keep)]
        return tuple(out)


def suffix_table(Wsk, W, depth, cap=0, log=None, limit=3_000_000):
    """(table, chain, states): the live-suffix automaton on the states that strips of W reach on either stream
    (transitions out of that set are dead: no strip takes them), as cascade_table does for the cascade."""
    C = Chain(Wsk, depth, cap)
    sid, states, rows = {(): 0}, [()], [None]

    def row(r):
        o = rows[r]
        if o is None:
            o = []
            for g in range(16):
                t = C.step(states[r], g)
                i = sid.get(t)
                if i is None:
                    i = sid[t] = len(states)
                    states.append(t)
                    rows.append(None)
                o.append(i)
            rows[r] = o
        return o
    TOP, BOT = (x.tolist() for x in S._topbot())
    nxt = {}
    for w_ in map(int, W):
        a, b, c = S.window_letters(w_)
        nxt.setdefault((a, b), []).append(c)
    for proj in (TOP, BOT):
        seen, fr = set(), []
        for (a, b) in nxt:
            v = (b, a, row(row(0)[proj[a]])[proj[b]])
            if v not in seen:
                seen.add(v)
                fr.append(v)
        while fr:
            new = []
            for (b, a, r) in fr:
                o = row(r)
                for c in nxt.get((a, b), ()):
                    v = (c, b, o[proj[c]])
                    if v not in seen:
                        seen.add(v)
                        new.append(v)
            fr = new
            if len(states) > limit:
                raise RuntimeError(f'more than {limit} states')
        if log:
            log(f'suffix cascade: {len(seen)} (letters, state) vertices on the {"top" if proj is TOP else "bottom"} stream')
    tab = np.full((len(states), 16), -1, dtype=np.int64)
    for r, o in enumerate(rows):
        if o is not None:
            tab[r] = o
    if log:
        ln = np.bincount([len(s) for s in states])
        log(f'suffix cascade depth {depth}{f" cap {cap}" if cap else ""}: {len(states)} states '
            f'({sum(o is not None for o in rows)} expanded), {len(C.vecs)} thread vectors, chain lengths {ln.tolist()}')
    return tab, C, states


def suffix_skeleton(Wsk, W, depth, cap=0, log=None):
    tab, _, _ = suffix_table(Wsk, W, depth, cap, log)

    def fn(s_, g):
        if s_ == S.DEAD:
            return S.DEAD
        n = int(tab[s_, g])
        return S.DEAD if n < 0 else n
    return S.Skeleton(fn, 0, f'suffix{depth}' + (f'-cap{cap}' if cap else ''))


if __name__ == '__main__':
    t0 = time.time()
    D = os.path.join(os.path.dirname(__file__), '..', 'hpc/units/data')
    adm = np.flatnonzero(pairwin.admissible_table())
    cl = lambda f: np.intersect1d(pairwin.class_members([int(r) for r in json.load(open(f))]), adm)   # noqa: E731
    Wsk = cl(os.environ.get('SKEL_CLASSES', os.path.join(D, 'S69_classes.json')))
    W = cl(os.environ.get('BASE_CLASSES', os.path.join(D, 'G134_classes.json')))
    suffix_table(Wsk, W, int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 0,
                 log=lambda m: print(f'{m} ({time.time() - t0:.0f}s)', flush=True))

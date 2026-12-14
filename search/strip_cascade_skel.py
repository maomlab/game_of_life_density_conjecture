"""The cascade skeleton as an ordinary skeleton table (2026-12-14), for search/strip_coupled_eta.py (CASCADE=1).

A run carries the joint up x down extension skeleton of a sector at every depth 1..d, each with total restart,
and with nested restarts (a restart at depth j restarts every deeper component).  See search/strip_cascade.py
for why this removes restart fakes on the sector's own windows: a bottom run's depth-j upward death needs the
top run's depth-(j-1) component to restart within the span (or a non-sector window in the strip), and key
balance carries the induction from depth 1 up.  The run automaton is deterministic and total, so phi
telescopes and the usual product builder applies.

The runs are those reachable as the top or the bottom run of a strip on the window set W: a BFS over
(last two column letters, run) for each of the two streams; transitions of runs outside that set are dead
(no strip reaches them)."""
import numpy as np

from gol_density import strips as S


def cascade_table(Wsk, W, depth, nested=True, log=None, restarts=None):
    """restarts: a dict, filled with {(run, letter): shallowest depth (1-based) restarted on that step}."""
    TU, TD = [], []
    for j in range(1, depth + 1):
        TU.append(S.skeleton_table(S.extension_skeleton(Wsk, j, 'up')).astype(np.int64))
        TD.append(S.skeleton_table(S.extension_skeleton(Wsk, j, 'down')).astype(np.int64))
    pair_id = [dict() for _ in range(depth)]
    pairs = [[] for _ in range(depth)]

    def pid(j, u, d):
        key = (u, d)
        i = pair_id[j].get(key)
        if i is None:
            i = len(pairs[j])
            pair_id[j][key] = i
            pairs[j].append(key)
        return i

    run_id, runs, rows = {}, [], []

    def rid(t):
        i = run_id.get(t)
        if i is None:
            i = len(runs)
            run_id[t] = i
            runs.append(t)
            rows.append(None)
        return i

    def row(r):
        o = rows[r]
        if o is not None:
            return o
        t = runs[r]
        o = []
        for g in range(16):
            nxt, forced, first = [], False, 0
            for j in range(depth):
                u, d = pairs[j][t[j]]
                nu, nd = TU[j][u, g], TD[j][d, g]
                if (nu < 0 or nd < 0 or forced) and not first:
                    first = j + 1
                if nu < 0 or nd < 0 or forced:
                    nu, nd = TU[j][0, g], TD[j][0, g]
                    nu, nd = (0 if nu < 0 else int(nu)), (0 if nd < 0 else int(nd))
                    forced = nested
                nxt.append(pid(j, int(nu), int(nd)))
            o.append(rid(tuple(nxt)))
            if restarts is not None and first:
                restarts[(r, g)] = first
        rows[r] = o
        return o

    start = rid(tuple(pid(j, 0, 0) for j in range(depth)))
    TOP, BOT = S._topbot()
    nxt_letters = {}
    for w_ in map(int, W):
        a, b, c = S.window_letters(w_)
        nxt_letters.setdefault((a, b), []).append(c)
    expanded = set()
    for proj in (TOP, BOT):
        seen = set()
        frontier = []
        for (a, b) in nxt_letters:
            r = row(row(start)[proj[a]])[proj[b]]
            v = (a, b, r)
            if v not in seen:
                seen.add(v)
                frontier.append(v)
        while frontier:
            new = []
            for (a, b, r) in frontier:
                expanded.add(r)
                o = row(r)
                for c in nxt_letters.get((a, b), ()):
                    v = (b, c, o[proj[c]])
                    if v not in seen:
                        seen.add(v)
                        new.append(v)
            frontier = new
        if log:
            log(f'cascade: {len(seen)} (letters, run) vertices on the {"top" if proj is TOP else "bottom"} stream')
    # the start must reach the strips' runs: expand everything reachable from it under the letters used
    tab = np.full((len(runs), 16), -1, dtype=np.int64)
    for r in range(len(runs)):
        if rows[r] is not None:          # every run a strip stream reaches (and the start's prefixes)
            tab[r] = rows[r]
    # runs reached only as transition targets keep dead rows: no strip reaches them
    if log:
        log(f'cascade depth {depth}{" nested" if nested else ""}: {len(runs)} runs ({len(expanded)} expanded), '
            f'joint states per depth {[len(p) for p in pairs]}')
    return tab, start


def cascade_skeleton(Wsk, W, depth, nested=True, log=None, restarts=None):
    tab, start = cascade_table(Wsk, W, depth, nested, log, restarts)
    assert start == 0

    def fn(s_, g):
        if s_ == S.DEAD:
            return S.DEAD
        n = int(tab[s_, g])
        return S.DEAD if n < 0 else n
    sk = S.Skeleton(fn, 0, f'cascade{depth}')
    return sk

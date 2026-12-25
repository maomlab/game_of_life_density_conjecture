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
import os

import numpy as np

from gol_density import strips as S


def cascade_parts(Wsk, depth):
    """[(windows, extension depth, first component of its cascade)] for the components 0 .. depth - 1.  Default: Wsk at depths
    1 .. depth.  CASCADE_DEEP=classes.json:J: the components of depth >= J from another (smaller) set.  CASCADE_PARTS=
    a.json:da,b.json:db,... (2026-12-25): whole cascades side by side, restarts nested within each; depth is then da + db + ..
    Any choice is sound: each component is a deterministic automaton with total restart."""
    import json
    from gol_density import pairwin
    rd = lambda f: np.intersect1d(pairwin.class_members([int(r) for r in json.load(open(f))]), np.flatnonzero(pairwin.admissible_table()))   # noqa: E731
    if os.environ.get('CASCADE_PARTS'):
        out = []
        for x in os.environ['CASCADE_PARTS'].split(','):
            f_, d_ = x.rsplit(':', 1)
            w_ = rd(f_)
            out += [(w_, j, j == 1) for j in range(1, int(d_) + 1)]
        assert len(out) == depth, f'CASCADE_PARTS has {len(out)} components, depth is {depth}'
        return out
    deep = os.environ.get('CASCADE_DEEP')
    if deep:
        f_, j0 = deep.rsplit(':', 1)
        w_ = rd(f_)
        return [(w_ if j >= int(j0) else Wsk, j, j == 1) for j in range(1, depth + 1)]
    return [(Wsk, j, j == 1) for j in range(1, depth + 1)]


def cascade_table(Wsk, W, depth, nested=True, log=None, restarts=None):
    """restarts: a dict, filled with {(run, letter): shallowest depth (1-based) restarted on that step}."""
    TU, TD = [], []
    parts = cascade_parts(Wsk, depth)
    if log and (os.environ.get('CASCADE_DEEP') or os.environ.get('CASCADE_PARTS')):
        log(f'cascade components (windows, depth): {[(len(w_), j) for w_, j, _ in parts]}')
    for Wj, j, _ in parts:
        TU.append(S.skeleton_table(S.extension_skeleton(Wj, j, 'up')).astype(np.int64))
        TD.append(S.skeleton_table(S.extension_skeleton(Wj, j, 'down')).astype(np.int64))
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

    # (2026-12-25) CASCADE_KEEP=file.npz (search/strip_keep.py): the truncated cascade.  keep_j lists the run prefixes
    # (u1, d1, .., uj, dj) of depth j that are remembered; a step into another prefix sets the components j, j+1, .. back
    # to their start state (nothing read), so the shorter prefix is all that is left.  Any lists are sound: the automaton
    # stays deterministic and total.  Depths without a list are kept in full
    keep = None
    if os.environ.get('CASCADE_KEEP'):
        assert restarts is None and nested
        z_ = np.load(os.environ['CASCADE_KEEP'])
        keep = [set(map(bytes, z_[f'keep_{j}'].astype(np.int32))) if f'keep_{j}' in z_.files else None for j in range(1, depth + 1)]
        if log:
            log(f'CASCADE_KEEP: {[len(k) if k is not None else "all" for k in keep]} run prefixes per depth')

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
                forced = forced and not parts[j][2]      # another cascade starts here
                nu, nd = TU[j][u, g], TD[j][d, g]
                if (nu < 0 or nd < 0 or forced) and not first:
                    first = j + 1
                if nu < 0 or nd < 0 or forced:
                    nu, nd = TU[j][0, g], TD[j][0, g]
                    nu, nd = (0 if nu < 0 else int(nu)), (0 if nd < 0 else int(nd))
                    forced = nested
                nxt.append((int(nu), int(nd)))
            if keep is not None:
                for j in range(depth):
                    if keep[j] is not None and np.array(nxt[:j + 1], dtype=np.int32).tobytes() not in keep[j]:
                        nxt[j:] = [(0, 0)] * (depth - j)
                        break
            nxt = [pid(j, *x) for j, x in enumerate(nxt)]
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
    cascade_table._last_pairs = pairs
    cascade_table._last_runs = runs     # (2026-12-19) the run tuples (per depth: pair index), for labels
    return tab, start


def recency_from_env():
    """RECENCY=L[:J[:label[:P]]] (2026-12-19, [CA] I.3) as the tuple of scarred_cascade, or None."""
    import os
    v = os.environ.get('RECENCY', '')
    if not v:
        return None
    f_ = v.split(':')
    return (int(f_[0]), int(f_[1]) if len(f_) > 1 else 1, f_[2] if len(f_) > 2 else 'none',
            int(f_[3]) if len(f_) > 3 else 1)


def cascade_skeleton(Wsk, W, depth, nested=True, log=None, restarts=None, recency='env'):
    """recency=(L, J, label): memory across deaths ([CA] I.3, 2026-12-19), see scarred_cascade; 'env' (the
    default) reads RECENCY, so every builder of the cascade (search, exact pipeline, checker, Lean export)
    makes the same skeleton."""
    if recency == 'env':
        recency = recency_from_env()
    if recency:
        return scarred_cascade(Wsk, W, depth, *recency, nested=nested, log=log)
    tab, start = cascade_table(Wsk, W, depth, nested, log, restarts)
    assert start == 0

    def fn(s_, g):
        if s_ == S.DEAD:
            return S.DEAD
        n = int(tab[s_, g])
        return S.DEAD if n < 0 else n
    sk = S.Skeleton(fn, 0, f'cascade{depth}')
    return sk


def scarred_cascade(Wsk, W, depth, L, J=1, label='none', P=1, nested=True, log=None):
    """The cascade with memory across deaths ([CA] I.3, 2026-12-19): states (run, c, z), where c is the
    number of columns since the last restart at depth <= J (capped at L) and z a label of that restart,
    kept while c < L, then forgotten.  label: 'none' (the recency counter R_L), 'j' (the shallowest depth
    restarted), 'run1' (the dying run's depth-1 component).  A function of the row-pair word through the cascade:
    deterministic and total, so sound on any window set like the cascade itself.  Why: the decoded fakes of
    units 186 and 178 are long sector runs cut by short bursts of other classes, with the excess density
    within ~5 columns of each burst on both sides; a restart erases what lay on the other side.
    P (2026-12-19): past L the counter runs on modulo P (states L .. L + P - 1) instead of stopping at L, so
    the phase of the columns since the restart is kept for ever; P = 1 is the saturating counter.  Why: the
    excess of unit 191's memory fake alternates in sign with the distance to the burst out to 12 columns
    (stripes of period 2), and the lift screen of that fake gives an imbalance of 0.085 for the parity (0.12
    and 0.14 for the counter mod 3 and 4) against 0.027-0.069 for distance-to-next or longer saturation."""
    restarts = {}
    tab, start = cascade_table(Wsk, W, depth, nested, log, restarts)
    assert start == 0
    rr = np.full(tab.shape, 0, dtype=np.int64)          # shallowest depth restarted on (run, letter), 0: none
    for (r_, g_), j_ in restarts.items():
        rr[r_, g_] = j_
    if label == 'run1':
        # the depth-1 component of each run (its index among the depth-1 pairs reached)
        comp1 = np.asarray([t[0] for t in cascade_table._last_runs[:tab.shape[0]]], dtype=np.int64)

    def lab(r_, j_):
        if label == 'none':
            return 0
        if label == 'j':
            return int(j_)
        if label == 'run1':
            return int(comp1[r_]) + 1
        raise ValueError(label)

    def fn(s_, g):
        if s_ == S.DEAD:
            return S.DEAD
        r_, c_, z_ = s_
        n = int(tab[r_, g])
        if n < 0:
            return S.DEAD
        j_ = int(rr[r_, g])
        if 0 < j_ <= J:
            return (n, 0, lab(r_, j_))
        c2 = c_ + 1 if c_ + 1 < L else L + (c_ + 1 - L) % P
        return (n, c2, z_ if c2 < L else 0)
    return S.Skeleton(fn, (0, L, 0), f'cascade{depth}-scar{L}-{J}-{label}' + (f'-mod{P}' if P > 1 else ''))

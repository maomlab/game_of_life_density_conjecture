"""Diagnostics of a coupled cascade fake (2026-12-16; paper/period2_09_cascade_roadmap D.1-D.3).

Input: the optimal dual of search/strip_coupled_eta.py (DUMP_DUAL=..npz) and the environment of the run that
produced it (SKEL_CLASSES, CASCADE=1, BASE_CLASSES, COUPLE).  The dual is decomposed greedily into cycles of
the product (as in strip_cascade_fake_decode.py); each cycle reads a periodic strip, whose top row pair (rows
-1, 0) and bottom row pair (rows 0, 1) are periodic row-pair words.  The cycles are weighted by their share of
the dual's mass (greedy weights).

  D.2 extension: does the top word extend upward by one (two) full rows of ALL admissible windows, and the
      bottom word downward?  Exact on a periodic word: a cycle in the graph (position mod n, last two cells
      of the new row(s)).  Every row pair of a period-2 configuration extends both ways, so mass on
      non-extendable cycles is what sound pruning on all windows (the forbidden-factor automata D_w, or the
      joint extension E_1 of all windows) would remove.
  D.1 depth profile: the cascade's restart map (strip_cascade_skel.cascade_table(restarts=)) gives, at each
      column of each stream, whether the run restarted; report the mass of 69 windows by the distance (in
      columns) to the nearest restart on either stream ([CR conj:thinslab]: >= 80 % within 2d + 2).
  D.3 separation: sep_n = max over row-pair words w of length n of |nu_top[w] - nu_bot[w]| and the total
      variation, n = 1..NSEP, on the greedy mixture; and the same for words read right after a restart.

usage: DUMP_DUAL=dual.npz [NCYC=4000] [NSEP=8] <env of the producing run> python3 search/strip_fake_diag.py DEPTH
"""
import json
import os
import sys
import time
from collections import Counter, defaultdict

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
import strip_coupled_eta as CE  # noqa: E402
from strip_cascade_skel import cascade_table  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
t0 = time.time()
depth = int(sys.argv[1])
ncyc = int(os.environ.get('NCYC', '4000'))
nsep = int(os.environ.get('NSEP', '8'))
names = [x for x in os.environ.get('COUPLE', 'rot,flip').split(',') if x]
z = np.load(os.environ['DUMP_DUAL'])
if 'idx' in z.files:          # sparse dump (strip_coupled_eta.py, large products)
    dual = np.zeros(int(z['n']))
    dual[z['idx']] = z['val'].astype(float)
else:
    dual = z['dual'].astype(float)
ADM = pairwin.admissible_table()
_base = [int(r) for r in json.load(open(os.environ['BASE_CLASSES']))]
W = np.intersect1d(pairwin.class_members(_base), np.flatnonzero(ADM)).astype(np.int64)
TOP, BOT = S._topbot()
s69 = {int(c) for c in json.load(open(os.path.join(ROOT, 'hpc/units/data/S69_classes.json')))}
g134 = {int(c) for c in json.load(open(os.path.join(ROOT, 'hpc/units/data/G134_classes.json')))}


def tag(c):
    return 'S' if c in s69 else ('G' if c in g134 else 'X')


# ---- the restart map of the same cascade (deterministic construction: same run numbering)
adm = np.flatnonzero(ADM)
sc_ = [int(r) for r in json.load(open(os.environ['SKEL_CLASSES']))]
Wsk = np.intersect1d(pairwin.class_members(sc_), adm)
restarts = {}
tab, start = cascade_table(Wsk, W, depth, True, None, restarts)
# the product numbers skeleton states as strips.Skeleton reaches them (skeleton_table's breadth-first order of
# the full skeleton: cascade x FORBID x WORDS, as in strip_coupled_eta.build); rebuild that chain and map each
# product state to its cascade run, then key the restart map and the table by product state
_sk = S.Skeleton(lambda s_, g: S.DEAD if s_ == S.DEAD or tab[s_, g] < 0 else int(tab[s_, g]), 0, 'casc')
from strip_cascade_skel import recency_from_env, scarred_cascade  # noqa: E402
if recency_from_env():
    # (2026-12-19) memory across deaths: states (run, counter, label); the run is the cascade's
    _sk = scarred_cascade(Wsk, W, depth, *recency_from_env())
_full, _inner = _sk, None
if os.environ.get('FORBID'):
    from strip_forbid import forbid_factor
    _full = S.product_skeleton(_sk, forbid_factor(int(os.environ['FORBID'])))
if os.environ.get('WORDS'):
    _inner = _full
    _full = S.with_words_env(_full)
S.skeleton_table(_full)
# the product graph exactly as strip_coupled_eta.build makes it (no LP: large products fit in memory)
PA = S.build_product_arrays(W, _full)
assert len(dual) == PA.nedges, (len(dual), PA.nedges)
cls_of = S.edge_window_classes(PA, W)
print(f'{len(_base)} classes, {len(W)} windows, depth {depth}: K {_full.K}, {PA.nedges} product edges '
      f'({time.time() - t0:.0f}s)', flush=True)


def _run(st):
    if st == S.DEAD:
        return -1
    if _inner is not None:
        st = _inner.states[st[0]]
    if os.environ.get('FORBID'):
        st = _sk.states[st[0]]
    if isinstance(st, tuple):             # a scarred cascade state (run, counter, label)
        st = st[0]
    return int(st)


run_of = np.array([_run(x) if x != S.DEAD else -1 for x in _full.states], dtype=np.int64)
restarts = {(i, g): restarts[(int(r), g)] for i, r in enumerate(run_of.tolist()) if r >= 0
            for g in range(16) if (int(r), g) in restarts}
# a table on product states giving the next state's run (for the numbering check)
tab = np.array([[int(tab[r, g]) if r >= 0 else -1 for g in range(16)] for r in run_of.tolist()])
print(f'restart map: {len(restarts)} (run, letter) steps restart ({time.time() - t0:.0f}s)', flush=True)

# ---- greedy cycle decomposition of the dual
tot = dual.sum()
sup = np.flatnonzero(dual > 1e-9 * tot)
src, dst = PA.src[sup], PA.dst[sup]
o = np.argsort(src, kind='stable')
sup, src, dst = sup[o], src[o], dst[o]
starts = np.searchsorted(src, np.arange(PA.nverts + 1))
rem = dual.copy()
cycles = []
for it in range(ncyc):
    e0 = int(sup[np.argmax(rem[sup])])
    if rem[e0] <= 1e-7 * tot:
        break
    path, pos, v, ok = [e0], {int(PA.src[e0]): 0}, int(PA.dst[e0]), True
    while v not in pos:
        pos[v] = len(path)
        lo, hi = starts[v], starts[v + 1]
        if lo == hi:
            ok = False
            break
        cand = sup[lo:hi]
        e = int(cand[np.argmax(rem[cand])])
        if rem[e] <= 0:
            ok = False
            break
        path.append(e)
        v = int(PA.dst[e])
    if not ok:
        rem[e0] = 0
        continue
    cyc = np.array(path[pos[v]:])
    m = rem[cyc].min()
    rem[cyc] -= m
    cycles.append((cyc, m))
wts = np.array([m * len(c) for c, m in cycles])
cover = wts.sum() / tot
wts = wts / wts.sum()
print(f'{len(cycles)} cycles carry {cover:.4f} of the dual mass ({time.time() - t0:.0f}s)', flush=True)

# consistency of the restart map's run numbering with the product's
bad = 0
for cyc, _ in cycles[:200]:
    for a, b in zip(cyc, np.roll(cyc, -1)):
        if tab[PA.k[a], TOP[PA.c[a]]] != run_of[PA.k[b]] or tab[PA.kk[a], BOT[PA.c[a]]] != run_of[PA.kk[b]]:
            bad += 1
print(f'run numbering check on 200 cycles: {bad} mismatches', flush=True)


# ---- D.2 periodic extension tests
ADML = np.zeros((64, 64, 64), bool)          # admissible windows as letter triples
for w_ in adm.tolist():
    ADML[S.window_letters(int(w_))] = True


class _A:
    def __getitem__(self, lmr):
        return ADML[lmr]


def code_of(l, m, r):
    return (l, m, r)


ADM = _A()


def col_up(x, u):
    """column letter: new row cells x (bit t) above the pair u (upper bit 2t, lower bit 2t+1)."""
    d = 0
    for t in (0, 1):
        d |= ((x >> t) & 1) << (3 * t) | ((u >> (2 * t)) & 1) << (1 + 3 * t) | ((u >> (2 * t + 1)) & 1) << (2 + 3 * t)
    return d


def col_dn(y, v):
    """column letter: the pair v (upper bit 2t, lower bit 2t+1) above new row cells y (bit t)."""
    d = 0
    for t in (0, 1):
        d |= ((v >> (2 * t)) & 1) << (3 * t) | ((v >> (2 * t + 1)) & 1) << (1 + 3 * t) | ((y >> t) & 1) << (2 + 3 * t)
    return d


def pair_of_upper(x, u):
    """the row pair (x, upper row of u): the pair one row up."""
    p = 0
    for t in (0, 1):
        p |= ((x >> t) & 1) << (2 * t) | ((u >> (2 * t)) & 1) << (2 * t + 1)
    return p


_cache = {}


def extends(word, colfun, rows=1):
    key = (tuple(word), colfun.__name__, rows)
    if key not in _cache:
        _cache[key] = _extends(word, colfun, rows)
    return _cache[key]


def _extends(word, colfun, rows=1):
    """Is there a periodic (bi-infinite) row next to the cyclic pair word (and a second beyond it, rows=2)?"""
    n = len(word)
    if rows == 1:
        cols = [[colfun(x, word[i]) for x in range(4)] for i in range(n)]
        # states (i, x_{i-1}, x_i); edge to (i+1, x_i, x_{i+1}) iff window (i-1, i, i+1) admissible
        alive = np.ones((n, 4, 4), bool)
        succ = {}
        for i in range(n):
            j, k = (i - 1) % n, (i + 1) % n
            for a in range(4):
                for b in range(4):
                    succ[(i, a, b)] = [c for c in range(4) if ADM[code_of(cols[j][a], cols[i][b], cols[k][c])]]
        changed = True
        while changed:
            changed = False
            indeg = np.zeros((n, 4, 4), int)
            for (i, a, b), cs in succ.items():
                if alive[i, a, b]:
                    for c in cs:
                        if alive[(i + 1) % n, b, c]:
                            indeg[(i + 1) % n, b, c] += 1
            for (i, a, b), cs in succ.items():
                if alive[i, a, b] and (indeg[i, a, b] == 0 or not any(alive[(i + 1) % n, b, c] for c in cs)):
                    alive[i, a, b] = False
                    changed = True
        return bool(alive.any())
    # two rows (up only: colfun is col_up; the second row is checked on the pair (x, upper row of u))
    # states (i, x_{i-1}, x_i, w_{i-1}, w_i) with w the row beyond x
    st = {}
    for i in range(n):
        j, k = (i - 1) % n, (i + 1) % n
        for a in range(4):
            for b in range(4):
                for p in range(4):
                    for q in range(4):
                        out = []
                        for c in range(4):
                            if not ADM[code_of(colfun(a, word[j]), colfun(b, word[i]), colfun(c, word[k]))]:
                                continue
                            pj, pi, pk = pair_of_upper(a, word[j]), pair_of_upper(b, word[i]), pair_of_upper(c, word[k])
                            for r in range(4):
                                if ADM[code_of(col_up(p, pj), col_up(q, pi), col_up(r, pk))]:
                                    out.append((c, r))
                        st[(i, a, b, p, q)] = out
    alive = set(st)
    changed = True
    while changed:
        changed = False
        indeg = Counter()
        for s in alive:
            i, a, b, p, q = s
            for c, r in st[s]:
                t = ((i + 1) % n, b, c, q, r)
                if t in alive:
                    indeg[t] += 1
        dead = [s for s in alive if indeg[s] == 0 or not any(((s[0] + 1) % n, s[2], c, s[4], r) in alive for c, r in st[s])]
        if dead:
            alive.difference_update(dead)
            changed = True
    return bool(alive)


# self-test: rows (live, dead) alternating is a still life: the pairs (live, dead) = 5 and (dead, live) = a
# extend both ways (one and two rows); two live rows (letter 15, stators) cannot occur.  Against the
# forbidden-factor tables of search/strip_forbid.py (independent code): on random words, a forbidden factor of
# width <= 5 found by min_width must be in F_up / F_down, and conversely.
assert extends([5] * 4, col_up, 1) and extends([5] * 4, col_dn, 1) and extends([5] * 4, col_up, 2)
assert extends([10] * 4, col_up, 1) and extends([10] * 4, col_dn, 1) and extends([10] * 4, col_up, 2)
assert not extends([15] * 4, col_up, 1) and not extends([15] * 4, col_dn, 1)
from strip_forbid import forbidden as _forbidden  # noqa: E402
_fu, _fd = _forbidden(4)
_rng = np.random.default_rng(1)


def _lin_ext(q, colfun):
    cols = [[colfun(x, u) for x in range(4)] for u in q]
    cur = {(a, b) for a in range(4) for b in range(4)}
    for i in range(1, len(q) - 1):
        cur = {(b, c) for a, b in cur for c in range(4) if ADM[code_of(cols[i - 1][a], cols[i][b], cols[i + 1][c])]}
    return bool(cur)


_nf = 0
for _ in range(2000):
    q = [int(x) for x in _rng.integers(0, 16, 4)]
    assert _lin_ext(q, col_up) == (not _fu[tuple(q)]), ('up', q)
    assert _lin_ext(q, col_dn) == (not _fd[tuple(q)]), ('down', q)
    _nf += (not _lin_ext(q, col_up)) + (not _lin_ext(q, col_dn))
print(f'self-test passed (2000 random width-4 words against strip_forbid: {_nf} forbidden sides agree)', flush=True)


def flipv(u):
    """the pair with its two rows exchanged (vertical flip of a row pair)."""
    out = 0
    for t in (0, 1):
        out |= ((u >> (2 * t)) & 1) << (2 * t + 1) | ((u >> (2 * t + 1)) & 1) << (2 * t)
    return out


def min_width(word, colfun, wmax=12):
    """The least width w of a cyclic factor of the word with no row next to it (the interior windows of the
    factor admissible), or 0 if every factor up to wmax extends."""
    n = len(word)
    cols = [[colfun(x, word[i]) for x in range(4)] for i in range(n)]
    for w in range(3, wmax + 1):
        for i in range(n):
            cur = {(a, b) for a in range(4) for b in range(4)}
            for q in range(1, w - 1):
                j, k, m = (i + q - 1) % n, (i + q) % n, (i + q + 1) % n
                cur = {(b, c) for a, b in cur for c in range(4) if ADM[code_of(cols[j][a], cols[k][b], cols[m][c])]}
                if not cur:
                    break
            if not cur:
                return w
    return 0


mw = Counter()
split = defaultdict(lambda: [0.0, 0.0])        # pure 69 / mixed: [mass, non-extendable mass]
for (cyc, m), w in zip(cycles, wts):
    c = PA.c[cyc]
    tw = [int(x) for x in TOP[c]]
    bw = [int(x) for x in BOT[c]]
    u1, d1 = extends(tw, col_up, 1), extends(bw, col_dn, 1)
    kind = 'pure69' if all(tag(int(x)) == 'S' for x in cls_of[cyc] if x >= 0) else 'mixed'
    split[kind][0] += w
    if not (u1 and d1):
        split[kind][1] += w
        a_ = min_width(tw, col_up) if not u1 else 99
        b_ = min_width(bw, col_dn) if not d1 else 99
        mw[min(a_, b_)] += w
print('D.2 by cycle kind (mass, non-extendable): ' + ', '.join(f'{k} {v[0]:.4f} / {v[1]:.4f}' for k, v in split.items()), flush=True)
print('D.2 non-extendable mass by least forbidden width (0: none up to 12): ' + ' '.join(f'{k}:{v:.4f}' for k, v in sorted(mw.items())), flush=True)

ext = {'top up 1': 0.0, 'bot down 1': 0.0, 'either 1': 0.0, 'top up 2': 0.0, 'bot down 2': 0.0, 'either 2': 0.0}
ext_chi = defaultdict(float)
nrows2 = int(os.environ.get('ROWS2', '1'))
chis = []
for (cyc, m), w in zip(cycles, wts):
    c = PA.c[cyc]
    tw = [int(x) for x in TOP[c]]
    bw = [int(x) for x in BOT[c]]
    u1 = extends(tw, col_up, 1)
    d1 = extends(bw, col_dn, 1)
    chi = PA.chi[cyc].astype(np.int64)
    ch = chi[chi != 127].sum() / len(cyc)
    chis.append(ch)
    ext['top up 1'] += w * (not u1)
    ext['bot down 1'] += w * (not d1)
    ext['either 1'] += w * (not (u1 and d1))
    ext_chi['ok1' if (u1 and d1) else 'bad1'] += w * ch
    if nrows2 and u1 and d1:
        u2 = extends(tw, col_up, 2)
        d2 = extends([flipv(x) for x in bw][::-1], col_up, 2)   # down-extension = up-extension of the flipped word
        ext['top up 2'] += w * (not u2)
        ext['bot down 2'] += w * (not d2)
        ext['either 2'] += w * (not (u2 and d2))
        ext_chi['ok2' if (u2 and d2) else 'bad2'] += w * ch
    elif nrows2:
        ext['either 2'] += w
        ext_chi['bad2'] += w * ch
chis = np.array(chis)
print(f'greedy mixture mean chi {float(wts @ chis):.6f} (eta {float(z["eta"]):.6g})', flush=True)
print('D.2 mass on non-extendable cycles: ' + ', '.join(f'{k} {v:.4f}' for k, v in ext.items()), flush=True)
print('D.2 chi contribution: ' + ', '.join(f'{k} {v:+.5f}' for k, v in ext_chi.items()) + f' ({time.time() - t0:.0f}s)', flush=True)

# ---- D.1 depth profile: 69-window mass by distance to the nearest restart (either stream)
hist = Counter()
hist_any = Counter()
for (cyc, m), w in zip(cycles, wts):
    n = len(cyc)
    c = PA.c[cyc]
    rt = np.array([(int(PA.k[e]), int(TOP[PA.c[e]])) in restarts for e in cyc])
    rb = np.array([(int(PA.kk[e]), int(BOT[PA.c[e]])) in restarts for e in cyc])
    r = rt | rb
    cl = cls_of[cyc]
    idx = np.flatnonzero(r)
    for i in range(n):
        if cl[i] < 0:
            continue
        if len(idx):
            dd = np.abs(idx - i)
            dist = int(min(dd.min(), (n - dd).min()))
        else:
            dist = 99
        hist_any[tag(int(cl[i]))] += w / n
        if tag(int(cl[i])) == 'S':
            hist[min(dist, 20)] += w / n
tS = sum(hist.values())
lim = 2 * depth + 2
near = sum(v for k, v in hist.items() if k <= lim) / tS
print(f'D.1 69-window mass by distance to the nearest restart (columns, either stream): '
      + ' '.join(f'{k}:{v / tS:.3f}' for k, v in sorted(hist.items())) + f'; within {lim}: {near:.3f}', flush=True)

# ---- D.3 separation profile
for cond in ('all', 'after restart'):
    out = []
    for nn in range(1, nsep + 1):
        ft, fb = defaultdict(float), defaultdict(float)
        for (cyc, m), w in zip(cycles, wts):
            n = len(cyc)
            c = PA.c[cyc]
            tw = TOP[c].tolist()
            bw = BOT[c].tolist()
            if cond == 'all':
                st_, sb_ = range(n), range(n)
            else:
                st_ = [i for i, e in enumerate(cyc) if (int(PA.k[e]), int(TOP[PA.c[e]])) in restarts]
                sb_ = [i for i, e in enumerate(cyc) if (int(PA.kk[e]), int(BOT[PA.c[e]])) in restarts]
            for i in st_:
                ft[tuple(tw[(i + q) % n] for q in range(nn))] += w / n
            for i in sb_:
                fb[tuple(bw[(i + q) % n] for q in range(nn))] += w / n
        keys = set(ft) | set(fb)
        diffs = sorted(((abs(ft[k] - fb[k]), k) for k in keys), reverse=True)
        tv = 0.5 * sum(d for d, _ in diffs)
        out.append((nn, diffs[0][0] if diffs else 0.0, tv, diffs[:3]))
    print(f'D.3 separation ({cond}): ' + '; '.join(f'n={nn} sep {s:.4f} tv {tv:.4f}' for nn, s, tv, _ in out), flush=True)
    for nn, s, tv, top3 in out[:5]:
        print(f'   n={nn} top words: ' + ', '.join(f'{"".join("%x" % x for x in k)} {d:.4f}' for d, k in top3), flush=True)
print(f'done ({time.time() - t0:.0f}s)', flush=True)

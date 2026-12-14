"""The flagged cascade (2026-12-14): a sector skeleton with total restart whose deaths must have a cause.

The hybrid (search/strip_coupled_eta.py, SKEL_CLASSES) restarts a run whenever it dies; on the sector's own
windows that admits fakes in which runs die once per period (the 69 at depth 4: 0.0154 against 0.00104 for
the restart product).  Here every death needs a cause visible in the strip.

Strip r (windows centred at row r) reads the row pairs (r-1, r) (top run) and (r, r+1) (bottom run).  The
depth-j upward extension of the bottom pair checks the windows centred at rows r, r-1, ..., r-j+1
(strips.extension_skeleton): row r's are strip r's own, and the rest are exactly what the top pair's
depth-(j-1) upward extension checks.  So in a real configuration the bottom run's depth-j upward part can
only die over a span on which
  - strip r has a window outside the skeleton's sector, or
  - the top run's depth-(j-1) component restarted (for j = 1, only the first),
and symmetrically for the top run's depth-j downward part and the bottom run's depth-(j-1) component.
(Deeper extensions imply shallower ones, and the top component's last restart before the span means its
extension covers the span.)

Runs carry the joint up x down extension skeleton of the sector at every depth 1..d, each with total
restart (on a death of either part, restart from the start state on the current letter).  A strip vertex is
(last two column letters, top run, bottom run, flags U_1..U_d, D_1..D_d); U_j is set when, since the bottom
run's depth-j restart, strip r read a non-sector window or the top run's depth-(j-1) component restarted
(generously including the restart edge itself), D_j symmetrically.  An edge on which the bottom's depth-j up
part dies without U_j (or this edge's own cause), or the top's depth-j down part dies without D_j, is
dropped: no real configuration uses it.  phi depends on (run, letter), so it telescopes as before.

On the sector's own windows the induction (depth 1 deaths need a non-sector window; by key balance the top
and bottom death frequencies agree; depth j deaths need depth j-1 restarts) leaves no death in any fake, so
eta <= the restart product's (0 for the 69 at depth 5).  On a larger window set deaths are tied to non-sector
windows within d rows.

The flags turn out to be redundant: the constraint is automatic in the product of all depths (a bottom
depth-j up death with the top's depth-(j-1) component alive over the span is impossible on any walk, since the
strip's windows and the top's extension form the extension).  So by default (FLAGS unset) the vertex is
(letters, top run, bottom run) and nothing is dropped; FLAGS=1 keeps the explicit check (it drops nothing).

NESTED=1: a restart of the depth-j component also restarts every deeper one (any deterministic restart policy
keeps phi telescoping, and the induction is unchanged: forced restarts follow shallower ones, which carry no
mass), so the components' restart times are nested and the runs fewer.

usage: SKEL_CLASSES=..json [BASE_CLASSES=..json] [METHOD=highspy-ipm|hpdhg:...] [SIZE_ONLY=1] [FLAGS=1] [NESTED=1]
       python3 search/strip_cascade.py DEPTH"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

t0 = time.time()
depth = int(sys.argv[1])
adm = np.flatnonzero(pairwin.admissible_table())
skc = [int(r) for r in json.load(open(os.environ['SKEL_CLASSES']))]
bc = json.load(open(os.environ['BASE_CLASSES'])) if os.environ.get('BASE_CLASSES') else skc
bc = bc['S'] if isinstance(bc, dict) else bc
Wsk = np.intersect1d(pairwin.class_members(skc), adm)
W = np.intersect1d(pairwin.class_members(sorted(set(map(int, bc)) | set(skc))), adm)
NESTED = bool(os.environ.get('NESTED'))
TOP, BOT = S._topbot()
insk = set(map(int, Wsk))

# component tables per depth: up and down extension automata, start-state restart vectors
TU, TD, RU, RD = [], [], [], []
for j in range(1, depth + 1):
    tu = S.skeleton_table(S.extension_skeleton(Wsk, j, 'up')).astype(np.int64)
    td = S.skeleton_table(S.extension_skeleton(Wsk, j, 'down')).astype(np.int64)
    TU.append(tu)
    TD.append(td)
    RU.append(tu[0])
    RD.append(td[0])
print(f'skeleton {len(skc)} classes ({len(Wsk)} windows), read on {len(W)} windows; up automata '
      f'{[t.shape[0] for t in TU]} ({time.time() - t0:.0f}s)', flush=True)

# joint (up, down) states per depth, interned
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


run_id = {}
runs = []
run_next = []        # per run: list of 16 (next run, upd mask, dnd mask, restart mask) or None


def rid(t):
    i = run_id.get(t)
    if i is None:
        i = len(runs)
        run_id[t] = i
        runs.append(t)
        run_next.append(None)
    return i


def step_run(r):
    """The 16 transitions of run r: (next run, up-died mask, down-died mask, restarted mask) per letter."""
    out = []
    t = runs[r]
    for g in range(16):
        nxt, upm, dnm, rsm = [], 0, 0, 0
        for j in range(depth):
            u, d = pairs[j][t[j]]
            nu, nd = TU[j][u, g], TD[j][d, g]
            forced = NESTED and rsm != 0          # a shallower component restarted on this letter
            if nu < 0 or nd < 0 or forced:
                if nu < 0:
                    upm |= 1 << j
                if nd < 0:
                    dnm |= 1 << j
                rsm |= 1 << j
                nu, nd = RU[j][g], RD[j][g]
                nu = 0 if nu < 0 else nu
                nd = 0 if nd < 0 else nd
            nxt.append(pid(j, int(nu), int(nd)))
        out.append((rid(tuple(nxt)), upm, dnm, rsm))
    run_next[r] = out
    return out


def go(r, g):
    o = run_next[r]
    if o is None:
        o = step_run(r)
    return o[g]


start_run = rid(tuple(pid(j, 0, 0) for j in range(depth)))
# strip graph on W: (a, b) -> [(c, chi, ns)]
b0, b1 = pairwin.bit_index(0, 0, 0), pairwin.bit_index(0, 0, 1)
nxt_letters = {}
for w_ in map(int, W):
    a, b, c = S.window_letters(w_)
    nxt_letters.setdefault((a, b), []).append((c, ((w_ >> b0) & 1) + ((w_ >> b1) & 1) - 1, w_ not in insk))
full = (1 << depth) - 1
FLAGS = bool(os.environ.get('FLAGS'))
NESTED = bool(os.environ.get('NESTED'))


def advance(U, D, ns, tres, bres, bup, tdn):
    """Check the causes and update the flags.  tres/bres: restart masks of top/bottom; bup: bottom up-died
    mask; tdn: top down-died mask.  Returns (ok, U', D')."""
    causeU = (full if ns else 0) | ((tres << 1) & full)     # depth j cause: ns, or top depth j-1 restart
    causeD = (full if ns else 0) | ((bres << 1) & full)
    if bup & ~(U | causeU):
        return False, 0, 0
    if tdn & ~(D | causeD):
        return False, 0, 0
    U2 = ((U | causeU) & ~bres) | (causeU & bres)
    D2 = ((D | causeD) & ~tres) | (causeD & tres)
    return True, U2, D2


vid = {}
verts = []
src, dst, chis, ktop, kbot = [], [], [], [], []
frontier = []
for (a, b) in nxt_letters:
    ta = go(go(start_run, TOP[a])[0], TOP[b])[0]
    ba = go(go(start_run, BOT[a])[0], BOT[b])[0]
    v = (a, b, ta, ba, 0, 0)
    if v not in vid:
        vid[v] = len(verts)
        verts.append(v)
        frontier.append(v)
dropped = 0
while frontier:
    new = []
    for v in frontier:
        a, b, T, B, U, D = v
        i = vid[v]
        for c, x, ns in nxt_letters.get((a, b), ()):
            tl, bl = TOP[c], BOT[c]
            T2, tup, tdn, tres = go(T, tl)
            B2, bup, bdn, bres = go(B, bl)
            if FLAGS:
                ok, U2, D2 = advance(U, D, ns, tres, bres, bup, tdn)
                if not ok:
                    dropped += 1
                    continue
            else:
                U2 = D2 = 0
            w = (b, c, T2, B2, U2, D2)
            k = vid.get(w)
            if k is None:
                k = len(verts)
                vid[w] = k
                verts.append(w)
                new.append(w)
            src.append(i)
            dst.append(k)
            chis.append(x)
            ktop.append(T * 16 + tl)
            kbot.append(B * 16 + bl)
    frontier = new
n, m = len(verts), len(src)
src, dst = np.array(src, dtype=np.int64), np.array(dst, dtype=np.int64)
chis = np.array(chis, dtype=np.int64)
ktop, kbot = np.array(ktop, dtype=np.int64), np.array(kbot, dtype=np.int64)
G = sp.csr_matrix((np.ones(m, dtype=np.int8), (src, dst)), shape=(n, n))
ncomp, lab = connected_components(G, directed=True, connection='strong')
sz = np.bincount(lab)
on = (lab[src] == lab[dst]) & ((sz[lab[src]] > 1) | (src == dst))
print(f'depth {depth}: {len(runs)} runs ({[len(p) for p in pairs]} joint states per depth), {n} vertices, {m} edges '
      f'({dropped} dropped for lack of a cause), {int(on.sum())} on cycles ({time.time() - t0:.0f}s)', flush=True)
if os.environ.get('SIZE_ONLY'):
    sys.exit(0)

# the LP: min eta s.t. chi + h(src) - h(dst) + phi(top key) - phi(bottom key) <= eta on the cycle edges
E = np.flatnonzero(on)
vs, vinv = np.unique(np.r_[src[E], dst[E]], return_inverse=True)
ks, kinv = np.unique(np.r_[ktop[E], kbot[E]], return_inverse=True)
me, nv, nk = len(E), len(vs), len(ks)
o_h, o_phi = 1, 1 + nv
rows = np.arange(me)
r_ = np.r_[rows, rows, rows, rows, rows]
c_ = np.r_[np.zeros(me, dtype=np.int64), o_h + vinv[:me], o_h + vinv[me:], o_phi + kinv[:me], o_phi + kinv[me:]]
v_ = np.r_[-np.ones(me), np.ones(me), -np.ones(me), np.ones(me), -np.ones(me)]
A = sp.csr_matrix((v_, (r_, c_)), shape=(me, 1 + nv + nk))
A.sum_duplicates()
rhs = -chis[E].astype(float)
nvar = 1 + nv + nk
lo, hi = np.full(nvar, -1e3), np.full(nvar, 1e3)
lo[0], hi[0] = -1.0, 1.0
# one h per strongly connected component fixed to 0
labv = lab[vs]
_, first = np.unique(labv, return_index=True)
lo[o_h + first] = hi[o_h + first] = 0.0
cvec = np.zeros(nvar)
cvec[0] = 1.0
print(f'LP: {me} rows, {nvar} columns ({time.time() - t0:.0f}s)', flush=True)
res = S._linprog(cvec, A, rhs, lo, hi, os.environ.get('METHOD', 'highspy-ipm'))
print(f'eta = {res.x[0] if res.x is not None else None!r} ({res.message}; {time.time() - t0:.0f}s)', flush=True)

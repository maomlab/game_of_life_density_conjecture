"""The matching conjecture H1 and exact tests of it.

Cell types of a period-2 configuration: S (stator: live in both generations), D (dead in both),
X, Y (rotor: live in one generation).  Density <= 1/2 is equivalent to freq(S) <= freq(D).

**H1 (radius-1 matching).**  In every period-2 configuration there is an injection from S to D
that sends each stator to one of its 8 neighbours.

H1 implies the period-2 density bound, by a local count, and more: for every finite set Q of cells,
#(S in Q) - #(D in Q) is at most the number of cells just outside Q (bounded discrepancy).  By
Hall's theorem and compactness H1 is equivalent to

    for every finite U inside S:   |N_D(U)| >= |U|,

where N_D(U) is the set of D cells adjacent to U.  A *Hall violator* is a finite U with
|U| > |N_D(U)|.  A window certificate is a matching given by a local rule; H1 only asks that a
matching exists, so it is not bounded by the window LPs.

This module tests H1 exactly on

* a torus configuration (:func:`matching_on_torus`): maximum bipartite matching;
* *all* configurations of a translation family at once (:func:`family_hall_test`): a configuration
  invariant under (a, b) is a word, a stator set invariant under (a, b) is a labelling of the word,
  and the largest Hall deficiency |U| - |N_D(U)| over all labelled words is a longest-path problem
  in a de Bruijn graph (Bellman-Ford).  Finite U and periodic U are both covered; U must be
  invariant under (a, b) itself (stator sets that are only invariant under a multiple are not).
"""
from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

from . import life, pairwin

try:
    import numba

    _njit = numba.njit(cache=True)
except Exception:  # pragma: no cover
    def _njit(f):
        return f


def matching_on_torus(A: np.ndarray, B: np.ndarray, radius: int = 1) -> tuple[int, int, int]:
    """(#S, #D, size of a maximum matching of S into D within the given Chebyshev radius)."""
    ty = life.cell_types(A, B)
    H, Wd = ty.shape
    S, D = np.argwhere(ty == 3), np.argwhere(ty == 0)
    did = -np.ones(ty.shape, dtype=np.int64)
    did[D[:, 0], D[:, 1]] = np.arange(len(D))
    rows, cols = [], []
    for dr in range(-radius, radius + 1):
        for dc in range(-radius, radius + 1):
            if dr == 0 and dc == 0:
                continue
            t = did[(S[:, 0] + dr) % H, (S[:, 1] + dc) % Wd]
            m = t >= 0
            rows.append(np.flatnonzero(m))
            cols.append(t[m])
    if not len(S):
        return 0, len(D), 0
    r, c = np.concatenate(rows), np.concatenate(cols)
    G = csr_matrix((np.ones(len(r)), (r, c)), shape=(len(S), max(len(D), 1)))
    G.sum_duplicates()
    match = maximum_bipartite_matching(G, perm_type="column")
    return len(S), len(D), int((match >= 0).sum())


# ---------------------------------------------------------------------------------------------
# families
# ---------------------------------------------------------------------------------------------

def family_offsets(a: int, b: int) -> list[int]:
    """Word offsets of the 8 neighbours for the family of (a, b): the cell (i, j) has index
    b i - a j.  Offsets can coincide (e.g. for (2, 1)); they are kept with multiplicity."""
    return [b * di - a * dj for di in (-1, 0, 1) for dj in (-1, 0, 1) if (di, dj) != (0, 0)]


def family_core(a: int, b: int):
    """The unlabelled de Bruijn graph of the family, trimmed to states on bi-infinite walks.

    Returns (wu, wv, r): arrays of the windows (2r + 1 cells of generation 0 and of generation 1,
    bit m = cell at index m) that are edges of the core.  Brute force over 2^(4r + 2) windows:
    r <= 6.
    """
    r = abs(a) + abs(b)
    if r > 6:
        raise ValueError("brute-force core only for |a| + |b| <= 6 (use csrc/fam_core_fast beyond)")
    L = 2 * r + 1
    offs = family_offsets(a, b)
    w = np.arange(1 << L, dtype=np.int64)
    cnt = sum((w >> (r + o)) & 1 for o in offs)
    ctr = (w >> r) & 1
    nxt = np.where(ctr == 1, (cnt == 2) | (cnt == 3), cnt == 3).astype(np.int64)
    adm = pairwin.admissible_table()
    us, vs = [], []
    for c0 in (0, 1):
        for c1 in (0, 1):
            cu = w[(ctr == c0) & (nxt == c1)]            # generation 0: centre c0, becomes c1
            cv = w[(ctr == c1) & (nxt == c0)]            # generation 1: centre c1, becomes c0
            step = max(1, (1 << 24) // max(1, len(cv)))
            for k in range(0, len(cu), step):
                U = np.repeat(cu[k:k + step], len(cv))
                V = np.tile(cv, len(cu[k:k + step]))
                pa = np.zeros(len(U), dtype=np.int64)
                pb = np.zeros(len(U), dtype=np.int64)
                for n, (wi, wj, t) in enumerate(pairwin.PAIR):
                    pos = r + b * wi - a * wj
                    pa |= (((U if t == 0 else V) >> pos) & 1) << n
                    pb |= (((V if t == 0 else U) >> pos) & 1) << n
                good = adm[pa] & adm[pb]
                us.append(U[good])
                vs.append(V[good])
    U, V = np.concatenate(us), np.concatenate(vs)
    NB = 2 * r
    mask = (1 << NB) - 1
    while True:                                           # trim to states with a predecessor and a successor
        src = (U & mask) | ((V & mask) << NB)
        dst = (U >> 1) | ((V >> 1) << NB)
        keep = np.isin(src, dst) & np.isin(dst, src)
        if keep.all():
            break
        U, V = U[keep], V[keep]
    return U, V, r


def core_from_states(a: int, b: int, states: np.ndarray):
    """Edges of the core from its states (uint64 as written by csrc/fam_core*: generation 0 in bits
    0 .. 2r-1, generation 1 in bits 2r .. 4r-1).  Returns (wu, wv, r) like :func:`family_core`."""
    r = abs(a) + abs(b)
    NB = 2 * r
    mask = (1 << NB) - 1
    S = np.sort(np.asarray(states, dtype=np.int64))
    offs = family_offsets(a, b)
    adm = pairwin.admissible_table()
    us, vs = [], []
    for u in (0, 1):
        for v in (0, 1):
            U, V = (S & mask) | (u << NB), (S >> NB) | (v << NB)
            good = np.ones(len(S), dtype=bool)
            for X, Y in ((U, V), (V, U)):
                cnt = sum((X >> (r + o)) & 1 for o in offs)
                c = (X >> r) & 1
                nxt = np.where(c == 1, (cnt == 2) | (cnt == 3), cnt == 3)
                good &= nxt == ((Y >> r) & 1).astype(bool)
            pa = np.zeros(len(S), dtype=np.int64)
            pb = np.zeros(len(S), dtype=np.int64)
            for n, (wi, wj, t) in enumerate(pairwin.PAIR):
                pos = r + b * wi - a * wj
                pa |= (((U if t == 0 else V) >> pos) & 1) << n
                pb |= (((V if t == 0 else U) >> pos) & 1) << n
            good &= adm[pa] & adm[pb]
            dst = (U >> 1) | ((V >> 1) << NB)
            i = np.minimum(np.searchsorted(S, dst), len(S) - 1)
            good &= S[i] == dst
            us.append(U[good])
            vs.append(V[good])
    return np.concatenate(us), np.concatenate(vs), r


MATCH_OFFSETS = {
    "king": [(di, dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if (di, dj) != (0, 0)],
    "orth": [(1, 0), (-1, 0), (0, 1), (0, -1)],
    "diag": [(1, 1), (1, -1), (-1, 1), (-1, -1)],
}


@_njit
def _longest_paths(src, dst, w, g, maxpass):
    """In-place longest-path relaxation; returns the passes used (maxpass + 1: still changing)."""
    for p in range(maxpass):
        changed = False
        for e in range(src.shape[0]):
            if g[src[e]] > -(1 << 40):
                v = g[src[e]] + w[e]
                if v > g[dst[e]]:
                    g[dst[e]] = v
                    changed = True
        if not changed:
            return p + 1
    return maxpass + 1


@dataclass
class FamilyHallResult:
    a: int
    b: int
    core_states: int
    labelled_states: int
    labelled_edges: int
    holds: bool                 #: no Hall violator invariant under (a, b), finite or periodic
    max_deficiency: int         #: largest |U| - |N_D(U)| over finite U (0 when H1 holds)
    max_lead: int               #: largest |U| - |N_D(U)| counted over a prefix of the word
    passes: int
    diverged: bool              #: a positive cycle: a periodic violator


def family_hall_test(a: int, b: int, core=None, maxpass: int = 2000, adjacency: str = "king") -> FamilyHallResult:
    """Exact test of H1 over every configuration invariant under (a, b) and every stator set U
    invariant under (a, b).

    Labelled graph: a state is 2r consecutive cells with their types and, for stators, whether they
    are in U; an edge is a window of 2r + 1 cells (valid as in the family's de Bruijn graph) and has
    the weight of its centre cell: +1 if it is a stator in U, -1 if it is a D cell with a neighbour
    in U (all 8 neighbours lie in the window), 0 otherwise.  A finite U is a walk whose labels are
    empty at both ends; its weight is |U| - |N_D(U)| per period of the translation.  So H1 holds in
    the family iff no walk from an unlabelled state to an unlabelled state has positive weight.

    ``adjacency``: which neighbours a stator may be matched to: "king" (the 8 neighbours: H1),
    "orth" (the 4 edge neighbours) or "diag" (the 4 corner neighbours).  The restricted versions
    are stronger statements; they serve as controls (the test must find violators when they
    exist) and measure how much room H1 has.
    """
    U, V, r = family_core(a, b) if core is None else core
    L, NB = 2 * r + 1, 2 * r
    mask = (1 << NB) - 1
    offs = [b * di - a * dj for di, dj in MATCH_OFFSETS[adjacency]]
    stat = U & V                                           # stator cells of each window
    nS = np.array([bin(int(s)).count("1") for s in np.unique(stat)])
    if nS.max() > 20:
        raise ValueError("too many stators in a window for the labelled graph")
    # enumerate the labelled edges window by window, grouped by the number of stators in the window
    src_c, dst_c, src_l, dst_l, wts = [], [], [], [], []
    cs = (U & mask) | ((V & mask) << NB)
    cd = (U >> 1) | ((V >> 1) << NB)
    pc = np.array([bin(int(s)).count("1") for s in stat])
    bitpos = np.arange(L)
    for n in np.unique(pc):
        idx = np.flatnonzero(pc == n)
        st = stat[idx]
        # positions of the n stator cells of each window
        pos = np.zeros((len(idx), max(n, 1)), dtype=np.int64)
        if n:
            bits = (st[:, None] >> bitpos[None, :]) & 1
            pos = np.argsort(-bits, axis=1, kind="stable")[:, :n]
        for sub in range(1 << n):                          # every subset of the stators as U
            lab = np.zeros(len(idx), dtype=np.int64)
            for q in range(n):
                if (sub >> q) & 1:
                    lab |= 1 << pos[:, q]
            ctr_in_U = (lab >> r) & 1
            nb_in_U = np.zeros(len(idx), dtype=bool)
            for o in offs:
                nb_in_U |= ((lab >> (r + o)) & 1) == 1
            ctr_dead = (((U[idx] | V[idx]) >> r) & 1) == 0
            wts.append(ctr_in_U - (ctr_dead & nb_in_U).astype(np.int64))
            src_c.append(cs[idx])
            dst_c.append(cd[idx])
            src_l.append(lab & mask)
            dst_l.append(lab >> 1)
    src_c, dst_c, src_l, dst_l, wts = (np.concatenate(x) for x in (src_c, dst_c, src_l, dst_l, wts))
    # node ids: (configuration state, label mask)
    key_s = np.stack([src_c, src_l], axis=1)
    key_d = np.stack([dst_c, dst_l], axis=1)
    nodes, inv = np.unique(np.concatenate([key_s, key_d]), axis=0, return_inverse=True)
    inv = inv.ravel()
    E = len(wts)
    si, di = inv[:E].astype(np.int64), inv[E:].astype(np.int64)
    empty = nodes[:, 1] == 0
    NEG = -(1 << 50)
    g = np.where(empty, 0, NEG).astype(np.int64)
    passes = _longest_paths(si, di, wts.astype(np.int64), g, maxpass)
    diverged = passes > maxpass
    max_def = int(g[empty].max())
    return FamilyHallResult(a, b, len(np.unique(cs)), len(nodes), E, (not diverged) and max_def <= 0,
                            max_def, int(g.max()), int(passes), diverged)

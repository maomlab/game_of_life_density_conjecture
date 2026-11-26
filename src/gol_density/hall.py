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


def private_neighbour_core(ty: np.ndarray, T: np.ndarray, periodic: bool = False) -> np.ndarray:
    """The largest subset of the stator set ``T`` in which no stator has a *private* dead neighbour
    (a dead cell adjacent to it and to no other member).

    A stator with a private dead neighbour belongs to no such subset, so removing all of them
    repeatedly leaves the largest one, whatever the order.  The result is empty iff every subset of
    ``T`` has a stator with a private dead neighbour.  That is the "private neighbour" strengthening
    of H1: if it held for every finite stator set, H1 would follow by induction (match the stator to
    its private dead neighbour, which no other member needs, and remove it).

    ``ty``: cell types (:func:`life.cell_types`; 0 = dead, 3 = stator).  ``periodic``: the array is
    a torus (``T`` may then be the whole periodic stator set); otherwise cells outside the array
    count as not dead, so ``ty`` should extend one cell beyond ``T``.
    """
    dead = ty == 0
    T = T.copy()
    shifts = [(dr, dc) for dr in (-1, 0, 1) for dc in (-1, 0, 1) if dr or dc]

    def shift(x, dr, dc):
        if periodic:
            return np.roll(x, (dr, dc), axis=(0, 1))
        out = np.zeros_like(x)
        H, W = x.shape
        out[max(dr, 0):H + min(dr, 0), max(dc, 0):W + min(dc, 0)] = x[max(-dr, 0):H - max(dr, 0),
                                                                       max(-dc, 0):W - max(dc, 0)]
        return out

    while True:
        cnt = sum(shift(T.astype(np.int8), dr, dc) for dr, dc in shifts)
        priv = dead & (cnt == 1)
        has = np.zeros_like(T)
        for dr, dc in shifts:
            has |= shift(priv, dr, dc)
        rm = T & has
        if not rm.any():
            return T
        T &= ~rm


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


# ---------------------------------------------------------------------------------------------
# vertical periods
# ---------------------------------------------------------------------------------------------

def cyclic_words(p: int, chunk: int = 1 << 21) -> np.ndarray:
    """All cyclic 3 x p words: p rows of 6 bits (column i of generation t at bit i + 3 t) whose
    cyclic triples of consecutive rows are admissible pair windows.  Array (n, p) of uint8.

    The open words of p - 1 rows are extended by the last row in chunks and filtered at once, so
    the 2.3e9 open words of 3 x 7 are never held together.
    """
    from .thin import words as W

    T = W.row_triples(3, W.make_sector("full"))
    adm = pairwin.admissible_table()
    if p == 3:
        x = T[:, :3].astype(np.uint8)
        xi = x.astype(np.int64)
        ok = adm[W.window_code_of_rows(xi[:, 1], xi[:, 2], xi[:, 0])]
        ok &= adm[W.window_code_of_rows(xi[:, 2], xi[:, 0], xi[:, 1])]
        return x[ok]
    key = T[:, 0] * 64 + T[:, 1]
    w, _ = W.enumerate_words(T, 3, p - 1, reps_only=False) if p > 4 else (T[:, :3].astype(np.uint8), None)
    out = []
    for a in range(0, len(w), chunk):
        y, _ = W._extend(w[a:a + chunk], None, T, key, 64, np.uint8, None)
        r = [y[:, j].astype(np.int64) for j in (p - 2, p - 1, 0, 1)]
        ok = adm[W.window_code_of_rows(r[0], r[1], r[2])] & adm[W.window_code_of_rows(r[1], r[2], r[3])]
        out.append(y[ok])
    return np.concatenate(out)


@dataclass
class VPeriodHallResult:
    p: int
    words: int
    core_words: int
    labelled_states: int
    labelled_edges: int
    holds: bool
    max_deficiency: int
    max_lead: int
    passes: int
    diverged: bool


def vperiod_hall_test(p: int, maxpass: int = 2000, adjacency: str = "king") -> VPeriodHallResult:
    """Exact test of H1 over every period-2 configuration of vertical period p and every stator set
    U of vertical period p (finite in the horizontal direction, or periodic).

    A configuration is a walk on two-column strips (p rows); an edge is a cyclic 3 x p word and
    carries its middle column.  With U as labels on the stators, the weight of an edge is
    #(U in the middle column) - #(D cells of the middle column with a neighbour in U); all the
    neighbours of the middle column are in the word.  H1 holds iff no walk from an unlabelled strip
    to an unlabelled strip has positive weight.  Memory grows like 30^p: p <= 5 here.
    """
    x = cyclic_words(p)                                    # uint8 rows; widened only after the trim
    n_words = len(x)

    def col_key(lo):                                       # two columns starting at column lo: 4 bits per row
        k = np.zeros(len(x), dtype=np.int64)
        for j in range(p):
            r = x[:, j].astype(np.int64)
            k |= (((r >> lo) & 3) | (((r >> (3 + lo)) & 3) << 2)) << (4 * j)
        return k
    while True:                                            # trim to words on bi-infinite walks
        kl, kr = col_key(0), col_key(1)
        ul, ur = np.unique(kl), np.unique(kr)
        both = np.intersect1d(ul, ur, assume_unique=True)
        keep = np.isin(kl, both) & np.isin(kr, both)
        if keep.all():
            break
        x = x[keep]
    x = x.astype(np.int64)
    kl, kr = col_key(0), col_key(1)
    # cell (column c, row j) has label bit 3 j + c
    a = np.zeros((len(x), 3 * p), dtype=np.int64)
    b = np.zeros_like(a)
    for j in range(p):
        for c in range(3):
            a[:, 3 * j + c] = (x[:, j] >> c) & 1
            b[:, 3 * j + c] = (x[:, j] >> (3 + c)) & 1
    stat = (a & b)
    dead_mid = np.stack([(1 - a[:, 3 * j + 1]) & (1 - b[:, 3 * j + 1]) for j in range(p)], axis=1)
    offs = MATCH_OFFSETS[adjacency]
    nb = [[3 * ((j + dj) % p) + 1 + di for di, dj in offs] for j in range(p)]     # neighbours of (1, j)
    nstat = stat.sum(axis=1)
    src_k, dst_k, src_l, dst_l, wts = [], [], [], [], []
    left_bits = np.array([3 * j + c for j in range(p) for c in (0, 1)])
    right_bits = np.array([3 * j + c for j in range(p) for c in (1, 2)])
    for n in np.unique(nstat):
        idx = np.flatnonzero(nstat == n)
        pos = np.argsort(-stat[idx], axis=1, kind="stable")[:, :max(n, 1)]
        for sub in range(1 << n):
            lab = np.zeros((len(idx), 3 * p), dtype=np.int64)
            for q in range(n):
                if (sub >> q) & 1:
                    lab[np.arange(len(idx)), pos[:, q]] = 1
            w = lab[:, 1::3].sum(axis=1)                   # U cells in the middle column
            for j in range(p):
                w -= dead_mid[idx, j] & (lab[:, nb[j]].max(axis=1))
            wts.append(w)
            src_k.append(kl[idx])
            dst_k.append(kr[idx])
            src_l.append((lab[:, left_bits] << np.arange(2 * p)).sum(axis=1))
            dst_l.append((lab[:, right_bits] << np.arange(2 * p)).sum(axis=1))
    src_k, dst_k, src_l, dst_l, wts = (np.concatenate(v) for v in (src_k, dst_k, src_l, dst_l, wts))
    nodes, inv = np.unique(np.concatenate([np.stack([src_k, src_l], axis=1), np.stack([dst_k, dst_l], axis=1)]),
                           axis=0, return_inverse=True)
    inv = inv.ravel()
    E = len(wts)
    si, di = inv[:E].astype(np.int64), inv[E:].astype(np.int64)
    empty = nodes[:, 1] == 0
    g = np.where(empty, 0, -(1 << 50)).astype(np.int64)
    passes = _longest_paths(si, di, wts.astype(np.int64), g, maxpass)
    diverged = passes > maxpass
    max_def = int(g[empty].max())
    return VPeriodHallResult(p, n_words, len(x), len(nodes), E, (not diverged) and max_def <= 0, max_def,
                             int(g.max()), int(passes), diverged)


# ---------------------------------------------------------------------------------------------
# a local matching rule for sets of maximum degree 3 (still lifes)
# ---------------------------------------------------------------------------------------------

#: neighbour offsets (row, column) in the bit order of the rule's 8-bit neighbourhood patterns
RULE_OFFSETS = [(dr, dc) for dr in (-1, 0, 1) for dc in (-1, 0, 1) if (dr, dc) != (0, 0)]


def degree3_rule() -> tuple[np.ndarray, int]:
    """The stored local matching rule for sets of maximum degree 3.

    Let L be a set of cells in which every cell has at most 3 of its 8 neighbours in L (every still
    life is one; this is the hypothesis of Elkies' theorem).  The rule tells each cell of L how to
    split one unit among its neighbours outside L, as a function of its own 3x3 neighbourhood
    only.  Returns ``(F, den)``: ``F[pattern * 8 + k]`` is the amount, in units of 1/den, that a
    cell with neighbourhood ``pattern`` (bit i = neighbour ``RULE_OFFSETS[i]`` is in L) sends to its
    neighbour in direction k.  den = 4: the amounts are 0, 1/4 and 1/2.

    :func:`verify_degree3_rule` checks that no cell outside L ever receives more than one unit.
    Consequences (Hall's theorem): the cells of L inject into adjacent cells outside L; for every
    finite region Q, #(L in Q) is at most the number of cells outside L in Q or next to Q; the
    density of L is at most 1/2.  The rule was found by linear programming (2026-11-14) and is one
    vertex of a polytope of valid rules; it is invariant under the 8 symmetries of the square.
    """
    import json
    from importlib import resources

    d = json.loads(resources.files("gol_density").joinpath("data", "matching_rule_deg3.json").read_text())
    assert [tuple(o) for o in d["offsets"]] == RULE_OFFSETS
    den = int(d["denominator"])
    F = np.zeros(256 * 8, dtype=np.int64)
    for key, (num, q) in d["rule"].items():
        pat, k = key.split(":")
        F[int(pat, 16) * 8 + int(k)] = num * den // q
    return F, den


def verify_degree3_rule(F: np.ndarray | None = None, den: int | None = None, hypothesis: str = "inner"):
    """Exact check of a local matching rule on every admissible 5x5 patch with a centre outside L.

    ``hypothesis`` says which patches are admissible:

    * ``"inner"`` (the weakest, so the strongest statement): each of the 8 neighbours of the centre
      that is in L has at most 3 neighbours in L (their neighbourhoods lie inside the patch);
      nothing is assumed about the outer ring.  4 364 936 patches.
    * ``"visible"``: every cell of L in the patch has at most 3 visible neighbours in L.
      4 006 830 patches.
    * ``"still"``: the patch is not refuted as part of a still life.  245 567 patches.

    Checked in integer arithmetic: every neighbourhood pattern with at most 3 neighbours in L sends
    exactly one unit, and only to neighbours outside L; in every admissible patch the centre
    receives at most one unit.  Returns ``(valid, patches, largest_load, den)``.
    """
    if F is None:
        F, den = degree3_rule()
    bit = lambda r, c: 5 * r + c  # noqa: E731
    codes = np.arange(1 << 25, dtype=np.int64)
    codes = codes[((codes >> bit(2, 2)) & 1) == 0]
    cells = [(2 + dr, 2 + dc) for dr, dc in RULE_OFFSETS] if hypothesis == "inner" else \
        [(r, c) for r in range(5) for c in range(5)]
    for r, c in cells:
        nbs = [(r + dr, c + dc) for dr, dc in RULE_OFFSETS if 0 <= r + dr < 5 and 0 <= c + dc < 5]
        hid = 8 - len(nbs)
        cnt = sum((codes >> bit(a, b)) & 1 for a, b in nbs)
        live = ((codes >> bit(r, c)) & 1) == 1
        if hypothesis == "still":
            good = np.where(live, (cnt <= 3) & (cnt + hid >= 2), ~((cnt == 3) & (hid == 0)))
        else:
            good = ~live | (cnt <= 3)
        codes = codes[good]
    ok = True
    for pat in range(256):
        if bin(pat).count("1") <= 3:
            sent = [int(F[pat * 8 + k]) for k in range(8)]
            ok &= sum(sent) == den and all(s >= 0 for s in sent)
            ok &= all(sent[k] == 0 for k in range(8) if (pat >> k) & 1)        # nothing is sent into L
    load = np.zeros(len(codes), dtype=np.int64)
    for dr, dc in RULE_OFFSETS:
        r, c = 2 + dr, 2 + dc
        live = ((codes >> bit(r, c)) & 1) == 1
        pat = np.zeros(len(codes), dtype=np.int64)
        for i, (er, ec) in enumerate(RULE_OFFSETS):
            pat |= ((codes >> bit(r + er, c + ec)) & 1) << i
        back = RULE_OFFSETS.index((-dr, -dc))                                   # direction towards the centre
        load += np.where(live, F[pat * 8 + back], 0)
    largest = int(load.max())
    return bool(ok and largest <= den), len(codes), largest, den


def apply_degree3_rule(live: np.ndarray) -> np.ndarray:
    """Load received by every cell of a torus configuration under the stored rule, in units of 1/4
    (the cells of L receive 0)."""
    F, _ = degree3_rule()
    L = np.asarray(live, dtype=np.int64)
    pat = np.zeros(L.shape, dtype=np.int64)
    for i, (dr, dc) in enumerate(RULE_OFFSETS):
        pat |= np.roll(L, (-dr, -dc), axis=(0, 1)) << i
    load = np.zeros(L.shape, dtype=np.int64)
    for k, (dr, dc) in enumerate(RULE_OFFSETS):
        sent = np.where(L == 1, F[pat * 8 + k], 0)        # what each cell sends in direction k
        load += np.roll(sent, (dr, dc), axis=(0, 1))      # arrives at the neighbour in that direction
    return load


# --- the half-boundary inequality for still lifes (2026-11-26) -----------------------------------

_PLUS = [(r, c) for r in (-1, 0, 1) for c in range(-2, 3)] + [(r, c) for r in (-2, 2) for c in (-1, 0, 1)]
_EDGE_CTX = [(dr, dc) for dr in (-1, 0, 1) for dc in (-1, 0, 1, 2)]


def half_boundary_still_rule() -> tuple[dict[int, int], int]:
    """The stored flow rule for still lifes: ({context: numerator}, denominator); see the data file."""
    import json
    from importlib import resources

    d = json.loads(resources.files("gol_density").joinpath("data", "half_boundary_rule_still.json").read_text())
    return {int(k): int(v) for k, v in d["flows"].items()}, int(d["den"])


def verify_half_boundary_still_rule():
    """Exact check of the half-boundary flow rule: in every still life, every finite Q has
    #live(Q) - #dead(Q) <= 1/2 * (orthogonal edges leaving Q).

    Each orthogonal edge carries a flow that depends on the 3 x 4 block around it (vertical edges:
    the transposed block), with |flow| <= 1/2.  The four edges at a cell see the 21-cell plus around
    it.  Checked in integer arithmetic on every plus that is consistent with a still life (each
    cell: live with at most 3 visible live neighbours and at least 2 possible; dead and not exactly 3
    when all its neighbours are visible), which includes every plus of every still life: the net
    outflow is >= 1 at a live centre and in [-1, 0] at a dead one.  Summing the net outflow over Q
    gives the inequality.  Returns ``(valid, patches, largest |flow| as a fraction of 1)``.
    """
    flows, den = half_boundary_still_rule()
    pi = {p: i for i, p in enumerate(_PLUS)}
    codes = np.arange(1 << len(_PLUS), dtype=np.int64)
    bit = lambda p: (codes >> pi[p]) & 1  # noqa: E731
    good = np.ones(len(codes), dtype=bool)
    for p in _PLUS:
        nbs = [(p[0] + a, p[1] + b) for a, b in RULE_OFFSETS if (p[0] + a, p[1] + b) in pi]
        hid = 8 - len(nbs)
        cnt = sum(bit(q) for q in nbs)
        live = bit(p) == 1
        good &= np.where(live, (cnt <= 3) & (cnt + hid >= 2), ~((cnt == 3) & (hid == 0)))
    codes = codes[good]
    bit = lambda p: (codes >> pi[p]) & 1  # noqa: E731
    table = np.zeros(1 << len(_EDGE_CTX), dtype=np.int64)
    for k, v in flows.items():
        table[k] = v

    def flow(r, c, transpose):
        ctx = np.zeros(len(codes), dtype=np.int64)
        for i, (dr, dc) in enumerate(_EDGE_CTX):
            ctx |= bit((r + dc, c + dr) if transpose else (r + dr, c + dc)) << i
        return table[ctx]

    net = flow(0, 0, False) + flow(0, 0, True) - flow(0, -1, False) - flow(-1, 0, True)
    live = bit((0, 0)) == 1
    ok = np.where(live, net >= den, (net >= -den) & (net <= 0))
    largest = max(abs(v) for v in flows.values())
    return bool(ok.all() and 2 * largest <= den), len(codes), largest / den

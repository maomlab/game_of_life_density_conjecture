"""Words of thin pair windows: enumeration and symmetry reduction.

A *thin window* is ``width`` columns wide (3 to 6) and ``k`` rows tall, in both generations.  A
*word* is a filling of it in which every 3x3 pair sub-window is permitted by a :class:`Sector`.

Rows are stored as integers: the cell in column i (0 .. width-1) of generation t is bit
``i + width * t`` of the row value.  A word is an array of k row values, row 0 first.

The *shape group* of the window has 8 elements: left-right mirror, exchange of the two generations,
and up-down flip.  The LP uses one word per orbit.
"""
from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from .. import allowed as allowed_mod
from .. import pairwin


@dataclass(frozen=True)
class Sector:
    """Which 3x3 pair windows a word may contain.

    ``allowed``: usable any number of times.  ``limited`` (optional): usable, but a word may contain
    at most ``max_limited`` of them in total.  Everything else is forbidden.  Only admissible codes
    may be marked.
    """

    name: str
    allowed: np.ndarray
    limited: np.ndarray | None = None
    max_limited: int = 0

    def __post_init__(self):
        adm = pairwin.admissible_table()
        assert (self.allowed <= adm).all(), "sector contains inadmissible windows"
        if self.limited is not None:
            assert (self.limited <= adm).all() and not (self.limited & self.allowed).any()


def make_sector(spec: str = "A2", extra_classes=(), restrict_classes=None, max_glue: int = 1) -> Sector:
    """Build a sector from a short description.

    ``spec``:
      * ``"base"``, ``"A1"``, ``"A2"``, ``"A3"``: every window in that allowed set (plus the classes
        in ``extra_classes``).  This is the *glue-free* sector of the set.
      * ``"full"``: every admissible window.
      * ``"<set>+g"`` (e.g. ``"A2+g"``): windows of the set without limit, and at most ``max_glue``
        other admissible windows per word.  The words of this sector are a subset of the full
        sector's, so its LP value is a lower bound for the full LP.

    ``restrict_classes``: keep only windows of these classes.  For a plain or full sector this
    restricts the words (a lower bound for the unrestricted LP).  For a ``+g`` sector the listed
    classes replace the named set as the unlimited part.
    """
    adm = pairwin.admissible_table()
    canon = pairwin.canon_table()
    incl = None
    if restrict_classes is not None:
        incl = np.isin(canon, canon[np.asarray(list(restrict_classes), dtype=np.int64)])
    if spec == "full":
        ok = adm.copy()
        if incl is not None:
            ok &= incl
        return Sector(spec, ok)
    glue = spec.endswith("+g")
    name = spec[:-2] if glue else spec
    ok = allowed_mod.allowed_table(name, extra_classes)
    label = spec + (f"+{len(list(extra_classes))}cls" if len(list(extra_classes)) else "")
    if glue:
        if incl is not None:
            ok = adm & incl
        return Sector(f"{label}(max {max_glue})", ok, adm & ~ok, max_glue)
    if incl is not None:
        ok &= incl
    return Sector(label, ok)


def take_columns(x, width: int, a: int, b: int):
    """Columns a .. b-1 of ``width``-wide rows, as (b-a)-wide rows."""
    n = b - a
    m = (1 << n) - 1
    return ((x >> a) & m) | (((x >> (width + a)) & m) << n)


def window_code_of_rows(r0, r1, r2, width: int = 3, col: int = 0):
    """Pair-window code of three consecutive rows at columns col .. col+2."""
    code = np.zeros(np.shape(r0), dtype=np.int64)
    for jj, r in enumerate((r0, r1, r2)):
        rr = take_columns(np.asarray(r, dtype=np.int64), width, col, col + 3)
        code |= (rr & 7) << (3 * jj)
        code |= ((rr >> 3) & 7) << (9 + 3 * jj)
    return code


def row_triples(width: int, sector: Sector) -> np.ndarray:
    """All triples of consecutive rows whose 3x3 sub-windows are permitted by the sector.

    Returns a lexicographically sorted int64 array of shape (n, 3), or (n, 4) when the sector has a
    limited part: the fourth column counts the limited windows of the triple.  Built from 3-wide
    triples by adding one column at a time (a join on the last two columns).
    """
    good3 = sector.allowed if sector.limited is None else (sector.allowed | sector.limited)
    r = np.arange(64)
    A, B, C = np.meshgrid(r, r, r, indexing="ij")
    T3 = np.argwhere(good3[window_code_of_rows(A, B, C)]).astype(np.int64)
    k3 = take_columns(T3, 3, 0, 2)
    key_left = (k3[:, 0] << 8) | (k3[:, 1] << 4) | k3[:, 2]
    order = np.argsort(key_left, kind="stable")
    key_left, T3s = key_left[order], T3[order]
    T, m = T3, 3
    while m < width:
        kr = take_columns(T, m, m - 2, m)
        key_right = (kr[:, 0] << 8) | (kr[:, 1] << 4) | kr[:, 2]
        lo = np.searchsorted(key_left, key_right, "left")
        cnt = np.searchsorted(key_left, key_right, "right") - lo
        idx = np.repeat(lo - np.r_[0, np.cumsum(cnt)[:-1]], cnt) + np.arange(cnt.sum())
        base = np.repeat(T, cnt, axis=0)
        newc = take_columns(T3s[idx], 3, 2, 3)
        nm = m + 1
        out = np.zeros_like(base)
        for t in (0, 1):
            out |= ((base >> (m * t)) & ((1 << m) - 1)) << (nm * t)
            out |= ((newc >> t) & 1) << (m + nm * t)
        T, m = out, nm
    T = T[np.lexsort((T[:, 2], T[:, 1], T[:, 0]))]
    if sector.limited is not None:
        glue = np.zeros(len(T), dtype=np.int64)
        for off in range(width - 2):
            glue += sector.limited[window_code_of_rows(T[:, 0], T[:, 1], T[:, 2], width, off)]
        T = np.column_stack([T, glue])
    return T


def row_maps(m: int):
    """Mirror and generation-exchange maps on rows of m cells x 2 generations."""
    r = np.arange(1 << (2 * m))
    mir = np.zeros_like(r)
    for t in (0, 1):
        for i in range(m):
            mir |= ((r >> (i + m * t)) & 1) << (m - 1 - i + m * t)
    pha = (r >> m) | ((r & ((1 << m) - 1)) << m)
    return mir, pha


def pack(rows: np.ndarray, bits: int) -> np.ndarray:
    """Pack rows (n, k) of ``bits`` bits each into codes (n, L) of uint64 words.

    Rows never straddle a word.  Codes are compared with :func:`lexmin` / :func:`equal` and
    deduplicated with ``np.unique(axis=0)``.
    """
    per = 64 // bits
    L = -(-rows.shape[1] // per)
    out = np.zeros((len(rows), L), dtype=np.uint64)
    for j in range(rows.shape[1]):
        out[:, j // per] |= rows[:, j].astype(np.uint64) << np.uint64(bits * (j % per))
    return out


def unpack(codes: np.ndarray, bits: int, k: int) -> np.ndarray:
    """Inverse of :func:`pack`: rows (n, k)."""
    per = 64 // bits
    mask = np.uint64((1 << bits) - 1)
    out = np.zeros((len(codes), k), dtype=np.int64)
    for j in range(k):
        out[:, j] = ((codes[:, j // per] >> np.uint64(bits * (j % per))) & mask).astype(np.int64)
    return out


def lexmin(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Row-wise lexicographic minimum of packed codes (most significant word last)."""
    less = np.zeros(len(a), dtype=bool)
    decided = np.zeros(len(a), dtype=bool)
    for c in range(a.shape[1] - 1, -1, -1):
        less |= ~decided & (a[:, c] < b[:, c])
        decided |= a[:, c] != b[:, c]
    return np.where(less[:, None], a, b)


def equal(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return (a == b).all(axis=1)


def group_images(rows: np.ndarray, m: int):
    """Images of words (n, k) of m-cell rows under the 8 shape-group elements.

    Yields ((mirror, exchange, flip), image) with the identity first.
    """
    mir, pha = row_maps(m)
    out = []
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                x = rows
                if a:
                    x = mir[x]
                if b:
                    x = pha[x]
                if c:
                    x = x[:, ::-1]
                out.append(((a, b, c), x))
    return out


def canon_keys(rows: np.ndarray, m: int, odd: int):
    """Canonical packed code and sign of keys given as rows (n, k) of m cells.

    The potential on keys is odd under the group element number ``odd`` (0: mirror, for horizontal
    keys; 2: up-down flip, for vertical keys) and even under the others.  The sign is +1 or -1
    according to the element that maps the key to its canonical image, and 0 when the key is fixed
    by an odd element (its potential is then forced to 0).
    """
    best, imgs = None, []
    for g, x in group_images(rows, m):
        p = pack(x, 2 * m)
        imgs.append((p, -1 if g[odd] else 1))
        best = p if best is None else lexmin(best, p)
    sign = np.zeros(len(best), dtype=np.int64)
    conflict = np.zeros(len(best), dtype=bool)
    for p, s in imgs:
        hit = equal(p, best)
        conflict |= hit & (sign == -s)
        sign = np.where(hit & (sign == 0), s, sign)
    sign[conflict] = 0
    return best, sign


def _extend(x, g, T, key, R, dt, gmax):
    kk = x[:, -2].astype(np.int64) * R + x[:, -1]
    lo = np.searchsorted(key, kk, "left")
    hi = np.searchsorted(key, kk, "right")
    cnt = hi - lo
    idx = np.repeat(lo - np.r_[0, np.cumsum(cnt)[:-1]], cnt) + np.arange(cnt.sum())
    y = np.column_stack([np.repeat(x, cnt, axis=0), T[idx, 2].astype(dt)])
    if gmax is None:
        return y, None
    gy = np.repeat(g, cnt) + T[idx, 3]
    keep = gy <= gmax
    return y[keep], gy[keep]


def enumerate_words(T: np.ndarray, width: int, k: int, max_limited: int | None = None,
                    reps_only: bool = True, chunk: int = 1 << 21):
    """Words of k rows built from the row triples ``T``.

    Returns ``(words, n_all)``: the orbit representatives under the shape group (all words if
    ``reps_only`` is false) as an array (n, k) of uint8 (uint16 for width >= 5), and the number of
    all words.  ``max_limited`` bounds the limited windows per word when T has a fourth column.
    """
    assert k >= 3
    R = 1 << (2 * width)
    key = T[:, 0] * R + T[:, 1]
    dt = np.uint8 if width <= 4 else np.uint16
    gmax = max_limited if T.shape[1] > 3 else None
    w = T[:, :3].astype(dt)
    gw = T[:, 3] if gmax is not None else None
    if gmax is not None:
        w, gw = w[gw <= gmax], gw[gw <= gmax]
    for _ in range(4, k):
        w, gw = _extend(w, gw, T, key, R, dt, gmax)
    reps, nall = [], 0
    for s0 in range(0, len(w), chunk):
        x = w[s0:s0 + chunk]
        if k > 3:
            x, _ = _extend(x, gw[s0:s0 + chunk] if gw is not None else None, T, key, R, dt, gmax)
        nall += len(x)
        if not reps_only:
            reps.append(x)
            continue
        code = pack(x, 2 * width)
        best = code.copy()
        for _, y in group_images(x, width)[1:]:
            best = lexmin(best, pack(y, 2 * width))
        reps.append(x[equal(code, best)])
    if not reps:
        return np.zeros((0, k), dtype=dt), 0
    return np.concatenate(reps), nall


def square_rot_inv(rows: np.ndarray, width: int) -> np.ndarray:
    """Inverse rotation by 90 degrees of width x width squares given as rows (n, width): the cell
    (i, r) goes to (r, width-1-i)."""
    out = np.zeros_like(rows)
    for r in range(width):
        for i in range(width):
            for t in (0, 1):
                out[:, width - 1 - i] |= ((rows[:, r] >> (i + width * t)) & 1) << (r + width * t)
    return out


def square_orbit(rows: np.ndarray, width: int) -> np.ndarray:
    """Canonical packed code of squares under the shape group."""
    best = None
    for _, y in group_images(rows, width):
        p = pack(y, 2 * width)
        best = p if best is None else lexmin(best, p)
    return best


def word_window_codes(x: np.ndarray, width: int = 3) -> np.ndarray:
    """Pair-window codes of all 3x3 sub-windows of words (n, k): array (n, k-2, width-2)."""
    n, k = x.shape
    out = np.zeros((n, k - 2, width - 2), dtype=np.int64)
    xi = x.astype(np.int64)
    for j in range(k - 2):
        for off in range(width - 2):
            out[:, j, off] = window_code_of_rows(xi[:, j], xi[:, j + 1], xi[:, j + 2], width, off)
    return out

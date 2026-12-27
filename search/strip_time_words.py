"""The coupling in time on wider blocks (ALL_PERIODS=1 TIME_WIDTH=w, 2026-12-26).

psi(3 x 3 block of x) - psi(the same block of F(x)) makes the dual's x and F(x) agree on 3 columns only: on 3 x 4 blocks they differed by 6 %, on 3 x 5 by 13 % (total variation, allS round 13,
eta 0.0112).  For period 2 the generation swap makes them agree on words of every length.  Any function Theta of a 3 x w block of the strip telescopes over the generations in the same way,
and Theta(last w columns of x) - Theta(those of F(x)) is a function of the edge if its states know the last w - 1 letters.  No new rows, 8^w / 2 columns (Theta is even under the vertical flip,
as the folded graph needs).

Strip letters: bit rr + 1 + 3 t = the cell in row rr = -1, 0, 1 at generation t; letters of a row pair: bit 0 outer, bit 1 inner row, + 2 for the next generation.  Codes of blocks: base 8, the oldest column first."""
import numpy as np


def last_letters(tab, n):
    """The last n letters of every state (16: before the start), checked on every step of the table."""
    K = len(tab)
    val = np.full((K, n), -1, dtype=np.int64)
    val[0], todo = 16, np.array([0])
    while len(todo):
        t = tab[todo]
        k, g = np.nonzero(t >= 0)
        new, i = np.unique(t[k, g], return_index=True)
        fresh = val[new, 0] < 0
        new, i = new[fresh], i[fresh]
        val[new] = np.hstack([val[todo[k[i]], 1:], g[i][:, None]])
        todo = new
    assert (val >= 0).all(), 'states that are not reached'
    k, g = np.nonzero(tab >= 0)
    assert np.array_equal(val[tab[k, g]], np.hstack([val[k, 1:], g[:, None]])), f'the table does not determine the last {n} letters'
    return val


def flip(code, w):
    """The code of a 3 x w block turned upside down."""
    out = np.zeros_like(code)
    for j in range(w):
        c = (code >> (3 * j)) & 7
        out |= (((c & 1) << 2) | (c & 2) | (c >> 2)) << (3 * j)
    return out


def history(tab, key, w):
    """(code of the last w - 1 columns of x, of F(x)) per vertex; 8^(w - 1) for vertices too close to the start."""
    key = np.asarray(key).astype(np.uint64)
    v = last_letters(np.asarray(tab).astype(np.int64), w - 1)
    k, q = (((key >> np.uint64(s)) & np.uint64(0x1FFFFFF)).astype(np.int64) for s in (25, 0))
    top, bot = v[k], v[q]
    ok = (top < 16).all(axis=1) & (bot < 16).all(axis=1)
    out = []
    for s in (0, 2):
        a, b = (top >> s) & 3, (bot >> s) & 3
        assert np.array_equal((a >> 1)[ok], (b >> 1)[ok]), 'the two row pairs disagree on the middle row'
        c = a | ((b & 1) << 2)
        out.append(np.where(ok, sum(c[:, j] << (3 * (w - 2 - j)) for j in range(w - 1)), 1 << (3 * (w - 1))))
    # the last two columns are in the key as well
    ab = [(key >> np.uint64(56)).astype(np.int64), ((key >> np.uint64(50)) & np.uint64(63)).astype(np.int64)]
    for t, h in enumerate(out):
        for j, l in enumerate(ab[::-1]):
            assert np.array_equal(((h >> (3 * j)) & 7)[ok], ((l >> (3 * t)) & 7)[ok]), 'history and key disagree'
    return out


def columns(tab, key, w):
    """For the solver: the two codes of history() in one word per vertex, the column of every block code, and the block (the smaller of it and its flip) of every column."""
    x, y = history(tab, key, w)
    code = np.arange(8 ** w)
    ids, at = np.unique(np.minimum(code, flip(code, w)), return_inverse=True)
    return (x.astype(np.uint64) << np.uint64(32)) | y.astype(np.uint64), at.ravel(), ids


def blocks(theta, ids, w):
    """Theta on all 8^w block codes from the values on ids."""
    full = np.zeros(8 ** w, dtype=np.asarray(theta).dtype)
    full[ids] = theta
    return full[np.minimum(np.arange(8 ** w), flip(np.arange(8 ** w), w))]

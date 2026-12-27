"""Forbid the row-pair words that the dual uses and that no further rows can continue (2026-12-25).

D_w (FORBID=w) rejects every row-pair word of w columns without a row above (or below), at a price: on all windows it multiplies the
rows of the base problem by 8 for w = 6, and most of those words never matter.  Here the words come from the dual itself:
csrc/orbit_sample.c lists the shortest row-pair words of sampled strips that cannot be continued by k further rows (any width, k = 1, 2, 3).  The most
frequent ones, closed under the generation swap and the vertical flip, are added to the automaton as an Aho-Corasick factor.

Why this is sound: bit 0 of a letter is the outer row.  If the word W on rows (i, i+1) of a period-2 configuration had no k rows
above, the configuration would not exist, wherever the pair is read; the flipped word has no k rows below.  Every chosen word is
checked again here (extendable(), independent of the C program).

usage: python3 search/strip_words.py TABLE.npz WORDS.txt OUT.npz SHARE MAXWORDS      (WORDS.txt: orbit_sample with WORDS=)
OUT.npz: tab, old, words (K x 24, -1 padded), like search/strip_split.py.  old leads to the automaton whose dual was sampled: to the one under
TABLE if TABLE is a fresh split (its own old is followed), to TABLE itself with DIRECT=1."""
import collections
import os
import sys
import time

import numpy as np

from strip_marked import letter_perms

GS, GF = letter_perms(16)
T0 = time.time()
say = lambda m: print(f'{m} ({time.time() - T0:.0f}s)', flush=True)   # noqa: E731


def _life(c, n):
    return (n == 3) | ((c == 1) & (n == 2))


def _allowed(k):
    """ok[u, v, x] for columns u, v, x of k + 2 rows at two phases (2 bits per row, row 0 = inner, 1 = outer, 2.. new): do the
    cells of rows 1..k in the middle column have period 2?  Returned as a function on arrays of column codes."""
    def f(u, v, x):
        good = np.ones(np.broadcast(u, v, x).shape, dtype=bool)
        for r in range(1, k + 1):
            for t in (0,) if int(os.environ.get('ALL_PERIODS', '0')) else (0, 1):      # all periods: only F(x) from x
                bit = lambda c, i: (c >> (2 * i + t)) & 1   # noqa: E731,B023
                n = sum(bit(c, i) for c in (u, v, x) for i in (r - 1, r, r + 1)) - bit(v, r)
                good &= _life(bit(v, r), n) == ((v >> (2 * r + 1 - t)) & 1)
        return good
    return f


def extendable(word, k):
    """Can the row-pair word (letters: bit 0 outer, bit 1 inner row, + 2 for the other phase) be continued by k rows outside?"""
    g = np.asarray(word)
    base = ((g >> 1) & 1) | (((g >> 3) & 1) << 1) | ((g & 1) << 2) | (((g >> 2) & 1) << 3)      # rows inner, outer
    new = np.arange(4 ** k) << 4
    f = _allowed(k)
    alive = np.ones((4 ** k, 4 ** k), dtype=bool)
    for j in range(2, len(g)):
        u, v, x = base[j - 2] | new, base[j - 1] | new, base[j] | new
        nxt = np.zeros_like(alive)
        for i in range(len(new)):                           # the new column's rows
            nxt[:, i] = (alive & f(u[:, None], v[None, :], x[i])).any(axis=0)
        alive = nxt
        if not alive.any():
            return False
    return True


def automaton(words):
    """Aho-Corasick: goto table (n x 16, -1 where a word is completed)."""
    child, end = [dict()], [False]
    for w in words:
        n = 0
        for g in w:
            if g not in child[n]:
                child[n][g] = len(child)
                child.append({})
                end.append(False)
            n = child[n][g]
        end[n] = True
    go = np.zeros((len(child), 16), dtype=np.int64)
    fail, todo = [0] * len(child), collections.deque()
    for g, m in child[0].items():
        go[0, g] = m
        todo.append(m)
    while todo:
        n = todo.popleft()
        end[n] = end[n] or end[fail[n]]
        go[n] = go[fail[n]]
        for g, m in child[n].items():
            fail[m] = go[n, g]
            go[n, g] = m
            todo.append(m)
    return np.where(np.array(end)[go], -1, go)


def product(tab, go):
    """States (table state, node) reached from (0, 0), those without a future removed; (tab, old)."""
    n = len(go)
    ids, front, out, no = np.full(len(tab) * n, -1, dtype=np.int64), np.array([0]), [], 1
    ids[0], order = 0, [np.array([0])]
    while len(front):
        k, q = front // n, front % n
        a, b = tab[k], go[q]
        t = np.where((a < 0) | (b < 0), -1, a * n + b)
        out.append(t)
        new = np.unique(t[t >= 0])
        new = new[ids[new] < 0]
        ids[new] = np.arange(no, no + len(new))
        no += len(new)
        order.append(new)
        front = new
    order, T = np.concatenate(order), np.concatenate(out)
    T = np.where(T < 0, -1, ids[np.maximum(T, 0)])
    live = np.ones(no, dtype=bool)
    while True:
        ok = ((T >= 0) & live[np.maximum(T, 0)]).any(axis=1) & live
        if (ok == live).all():
            break
        live = ok
    T = np.where((T >= 0) & live[np.maximum(T, 0)], T, -1)
    seen = np.zeros(no, dtype=bool)
    seen[0], front = True, np.array([0])
    while len(front):
        x = np.unique(T[front][T[front] >= 0])
        front = x[~seen[x]]
        seen[front] = True
    num = np.cumsum(seen) - 1
    T = T[seen]
    return np.where(T >= 0, num[np.maximum(T, 0)], -1), order[seen] // n


def main():
    ftab, fw, out, share, maxw = sys.argv[1], sys.argv[2], sys.argv[3], float(sys.argv[4]), int(sys.argv[5])
    z = np.load(ftab)
    tab = z['tab'].astype(np.int64)
    cnt, rows = collections.Counter(), {}
    norm = collections.Counter()
    lines = [tuple(map(int, x.split())) for x in open(fw)]
    for x in lines:
        norm[x[0]] += 1
    for x in lines:
        w = x[2:]
        orb = {w, tuple(GS[list(w)].tolist()), tuple(GF[list(w)].tolist()), tuple(GS[GF[list(w)]].tolist())}
        r = min(orb)
        cnt[r] += 1
        rows[r] = min(rows.get(r, 9), x[0]) if w in orb else x[0]
    total, got, chosen = sum(cnt.values()), 0, []
    for r, c in cnt.most_common():
        if got >= share * total or len(chosen) >= maxw or c < 2:
            break
        got += c
        chosen.append(r)
    say(f'{len(lines)} samples ({dict(norm)} by rows), {len(cnt)} words up to symmetry; {len(chosen)} chosen, {got / max(total, 1):.3f} of the samples')
    words = set()
    for r in chosen:
        k = rows[r]
        orb = [r, tuple(GS[list(r)].tolist()), tuple(GF[list(r)].tolist()), tuple(GS[GF[list(r)]].tolist())]
        assert not extendable(r, k) or not extendable(orb[2], k), f'{r} can be continued by {k} rows'
        words |= set(orb)
    say('every chosen word checked: no continuation by its number of rows')
    if words:
        go = automaton(sorted(words))
        T, old = product(tab, go)
    else:
        T, old = tab, np.arange(len(tab))
    say(f'{len(words)} words with their images; {len(T)} states over {len(tab)}')
    inner = z['old'].astype(np.int64) if 'old' in z.files and not int(os.environ.get('DIRECT', '0')) else np.arange(len(tab))
    W = np.full((len(words), 24), -1, dtype=np.int64)
    for i, w in enumerate(sorted(words)):
        W[i, :len(w)] = w
    np.savez(out, tab=T.astype(np.int32), old=inner[old].astype(np.int32), words=W, words_before=z['words_all'] if 'words_all' in z.files else W[:0],
             words_all=np.concatenate([z['words_all'], W]) if 'words_all' in z.files else W)


if __name__ == '__main__':
    main()

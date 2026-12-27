"""Splitting states where the dual breaks flip invariance (2026-12-25).

A row pair is the top pair of one strip and the bottom pair of the next, so in a configuration the words of the top pairs and
of the bottom pairs have the same law; with the symmetries folded in, the law of a row-pair word is invariant under the
vertical flip.  The potential phi(state, letter) enforces this only for (state, next letter).  Given the dual of a solved LP
(search/strip_implicit_lp.py), csrc/orbit_defect.c adds up the exact masses M of (previous state s, letter g, next letter g'),
and D = M - flip(M) is what a potential with one more column of memory would see.  For a state k the entries (s, g) with
s -g-> k have D summing to 0; if different entries have opposite D, k merges pasts that should be told apart.  Such k are
split in two by the sign of <sigma, D(s, g)>, sigma in {-1, 1}^16 chosen to separate as much as possible, those with the
largest separated mass first.  A state that is its own image under some symmetries is split into classes that these keep, or
that its flips exchange (then an entry fixed by such a flip is a third class), whichever separates more.  The new automaton runs over the old one (states (k, class of the entry)), deterministic and
as total as before, so it is sound whatever the choice; a potential of the old one lifts to it, so the value cannot rise.
Repeating this lengthens the memory where it is needed.

With GROW the splits are ranked by separated mass per added row (counted exactly for each split alone), and stop when the
estimated number of rows has grown by that fraction or SHARE is reached.  ONLY=keep.npz: split just the orbits that a trial (a generous
split, solved roughly) showed to be worth their rows (search/strip_split_gain.py).
LETTERS=n: the new states also know the last n letters (few rows more once the splits are deep: a vertex knows two columns already).
LETTER_SHARE=x: only the states with the share x of the dual's mass know n letters, the others LETTER_REST (2).

usage: python3 search/strip_split.py EDGES_PREFIX CKPT.npz OUT.npz MAXNEW [SHARE=0.8 of the separable mass] [GROW]
OUT.npz: tab (K x 16, -1 = reject, state 0 = start), old (the old state under each new one): SKEL_TABLE= of strip_implicit_lp.py."""
import os
import subprocess
import sys
import tempfile
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strip_implicit_lp as L                     # noqa: E402
from strip_marked import letter_perms, iso        # noqa: E402

GS, GF = letter_perms(16)
EPS = 1e-15                                       # masses below this count as 0 (the total mass is 1)


def separate(D, k, n, proj=None, rounds=12):
    """Per state the best two-class split found: D [m, letters] entry vectors, k [m] their states (0..n-1), proj: symmetrizes sigma
    [n, letters].  Returns (<sigma, D> per entry, separated mass per state)."""
    proj = proj or (lambda x: x)
    best, bestval = np.zeros(n), np.zeros(len(k))
    big = np.zeros(n, dtype=np.int64)                            # start: the entry with the largest |D|; and the coordinates
    big[k[np.argsort(np.abs(D).sum(axis=1), kind='stable')]] = np.argsort(np.abs(D).sum(axis=1), kind='stable')
    lead = np.stack([np.bincount(k, np.abs(D[:, g]), n) for g in range(D.shape[1])], axis=1)
    one = np.zeros((n, D.shape[1]))
    one[np.arange(n), lead.argmax(axis=1)] = 1
    for sig in (np.sign(D[big]), one):
        sig = proj(sig)
        for _ in range(rounds):
            x = np.einsum('ij,ij->i', sig[k], D)
            P, N = x > EPS, x < -EPS
            A = np.stack([np.bincount(k[P], D[P, g], n) for g in range(D.shape[1])], axis=1)
            sig = np.sign(np.where(np.abs(A) > EPS, A, 0))
            sig = np.sign(np.round(proj(sig), 6))
        B = np.stack([np.bincount(k[N], D[N, g], n) for g in range(D.shape[1])], axis=1)
        val = np.abs(A).sum(axis=1) + np.abs(B).sum(axis=1)
        up = val > best
        best = np.where(up, val, best)
        bestval = np.where(up[k], x, bestval)
    return bestval, best


def main():
    pre, ck, out, maxnew = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    share = float(sys.argv[5]) if len(sys.argv) > 5 else 0.8
    grow = float(sys.argv[6]) if len(sys.argv) > 6 else 0.0
    t0 = time.time()
    say = lambda m: print(f'{m} ({time.time() - t0:.0f}s)', flush=True)   # noqa: E731
    K = int(np.fromfile(pre + '.tab', dtype=np.int32, count=1)[0])
    tab = np.fromfile(pre + '.tab', dtype=np.int32, offset=4).reshape(K, 16).astype(np.int64)
    mu = np.maximum(np.load(ck)['mu'], 0).astype(np.float64)
    mu /= mu.sum()
    with tempfile.TemporaryDirectory(dir=os.environ.get('EDGES_DIR')) as td:
        fm, fo = os.path.join(td, 'mu'), os.path.join(td, 'm')
        mu.tofile(fm)
        subprocess.run([L.binary('orbit_defect'), pre, fm, fo], check=True)
        M = np.fromfile(fo, dtype=np.float64).reshape(K * 16, 16)
    M /= M.sum()
    ss, sv = L.smap(tab, GS), L.smap(tab, GF)
    s, g = np.arange(K * 16) // 16, np.arange(K * 16) % 16
    cs, cv = ss[s] * 16 + GS[g], sv[s] * 16 + GF[g]              # the images of an entry
    M = (M + M[cs][:, GS]) / 2
    D = (M - M[cv][:, GF]) / 2
    now = np.stack([np.bincount(s, M[:, h], K) for h in range(16)], axis=1)        # the previous letter's own check
    first = M.sum(axis=1).reshape(K, 16)
    say(f'{K} states; flip defect at (state, letter) {np.abs(first - first[sv][:, GF]).sum() / 2:.5f} (enforced by the LP), with one more column {np.abs(D).sum():.5f}')
    del now
    e = np.flatnonzero((M.sum(axis=1) > 0) | (M[cv].sum(axis=1) > 0))
    e = np.union1d(np.union1d(e, cs[e]), np.union1d(cv[e], cs[cv[e]]))
    to = tab.reshape(-1)[e]
    assert (to >= 0).all()
    De = D[e]
    # one decision per orbit of states, made at its smallest member and carried over by the symmetries
    idn = np.arange(K)
    H = np.stack([ss == idn, sv == idn, ss[sv] == idn])          # which of s, v, sv keep the state
    orb = np.minimum.reduce([idn, ss, sv, ss[sv]])
    rep = orb == idn
    sel = rep[to]
    es, tos = e[sel], to[sel]
    LP = [GS, GF, GS[GF]]

    def proj(flipsign):
        def f(x):
            y, m = x.copy(), np.ones(len(x))
            for h, (lp, sg) in enumerate(zip(LP, (1, flipsign, flipsign))):
                y += np.where(H[h][:, None], sg * x[:, lp], 0)
                m += H[h]
            return y / m[:, None]
        return f
    xa, va = separate(D[es], tos, K, proj(-1))                   # classes kept by the state's own symmetries
    xb, vb = separate(D[es], tos, K, proj(1))                    # classes exchanged by its flips
    useb = (H[1] | H[2]) & (vb > va)
    size = 4 // (1 + H.sum(axis=0))                              # members of the orbit
    v0 = np.where(rep, np.where(useb, vb, va), 0) * size
    total = float(v0.sum())
    sym = H.any(axis=0)
    say(f'separable in two classes: {total:.5f} on {int((v0 > 0).sum())} orbits of states ({float(v0[sym].sum()):.5f} on {int((v0[sym] > 0).sum())} with a symmetry of their own)')
    t1 = np.maximum(tab.reshape(-1), 0)
    live = tab.reshape(-1) >= 0
    csv = cs[cv]
    base = np.zeros(K * 16, dtype=np.int64)                      # the class of every entry of a representative
    base[es] = np.where(useb[tos], np.where(xb > EPS, 1, 0), np.where(xa > EPS, 1, 0))
    tie = np.ones(K * 16, dtype=bool)                            # exchanged classes: an entry without a sign goes by its number
    tie[es] = np.abs(xb) <= EPS
    i = np.flatnonzero(live & rep[t1] & useb[t1] & tie)
    k_, m_, n_ = t1[i], i.copy(), np.full(len(i), 1 << 60, dtype=np.int64)
    m_ = np.where(H[0][k_], np.minimum(m_, cs[i]), m_)
    n_ = np.where(H[1][k_], np.minimum(n_, cv[i]), n_)
    n_ = np.where(H[2][k_], np.minimum(n_, csv[i]), n_)
    base[i] = np.where(m_ < n_, 0, np.where(m_ > n_, 1, 2))

    def labels(chosen):                                          # classes of all entries; chosen: representatives
        lab = np.zeros(K * 16, dtype=np.int64)
        i = np.flatnonzero(chosen[t1] & live)
        lab[i] = base[i]
        k_ = t1[i]
        for m, ok in ((cs, ~H[0][k_]), (cv, ~H[1][k_] & ~H[2][k_]), (csv, ~H.any(axis=0)[k_])):   # one map per other member
            lab[m[i[ok]]] = base[i[ok]]
        return lab
    cand = v0 > 0
    key = -np.where(cand, v0, 0)
    if grow > 0:
        with tempfile.TemporaryDirectory(dir=os.environ.get('EDGES_DIR')) as td:
            fl, fo = os.path.join(td, 'lab'), os.path.join(td, 'cost')
            labels(cand).astype(np.uint8).tofile(fl)
            subprocess.run([L.binary('orbit_defect'), pre, fl, fo, 'count'], check=True)
            cost = np.bincount(orb, np.fromfile(fo, dtype=np.int64), K)
        ne = int(np.fromfile(pre + '.meta', dtype=np.int64)[1])
        key = -np.where(cand, v0 / (cost + 1e-7 * ne), 0)
    order = np.argsort(key, kind='stable')
    cum = np.cumsum(v0[order])
    n = int(min(np.searchsorted(cum, share * total) + 1, maxnew // 4, cand.sum()))
    if grow > 0:
        cc = np.cumsum(cost[order]) / ne
        for x in (0.02, 0.05, 0.1, 0.2, 0.3, 0.5, 1.0):
            m_ = min(int(np.searchsorted(cc, x)), int(cand.sum()) - 1)
            say(f'  rows +{100 * x:.0f} %: {m_} orbits, {cum[m_] / total:.3f} of the separable mass')
        n = max(1, min(n, int(np.searchsorted(cc, grow))))
        say(f'estimated growth {100 * cc[n - 1]:.1f} %')
    chosen = np.zeros(K, dtype=bool)
    chosen[order[:n]] = True                                     # representatives
    if os.environ.get('ONLY'):                                   # just the orbits kept by strip_split_gain.py after a trial
        chosen[:] = False
        chosen[np.load(os.environ['ONLY'])['keep']] = True
        assert (rep & cand)[chosen].all()
        n = int(chosen.sum())
        cum = np.full(max(n, 1), float(v0[chosen].sum()))
        say(f'ONLY: {n} orbits' + (f', alone {cost[chosen].sum() / ne:.3f} of the rows' if grow > 0 else ''))
    say(f'splitting {n} orbits, {int(size[chosen].sum())} states: {cum[n - 1]:.5f} of the separable mass')
    lab = labels(chosen)
    # the new automaton: states (k, label), found from the start state
    num = np.full(3 * K, -1, dtype=np.int64)
    num[0], keys, front, rows = 0, [np.array([0])], np.array([0]), []
    nk = 1
    while len(front):
        k = front // 3
        t = tab[k]
        nx = np.where(t >= 0, 3 * t + lab[k[:, None] * 16 + np.arange(16)], -1)
        rows.append(nx)
        u = np.unique(nx)
        u = u[u >= 0]
        front = u[num[u] < 0]
        num[front] = nk + np.arange(len(front))
        nk += len(front)
        keys.append(front)
    keys, rows = np.concatenate(keys), np.concatenate(rows)
    T = np.where(rows >= 0, num[np.maximum(rows, 0)], -1)
    old = keys // 3
    ok = T >= 0
    assert (old[T[ok]] == tab[old][ok]).all() and (ok == (tab[old] >= 0)).all()
    if int(os.environ.get('LETTERS', '0')):                      # every state also remembers the last n letters
        from strip_mirror import with_letters
        n_, most, share_ = int(os.environ['LETTERS']), None, float(os.environ.get('LETTER_SHARE', '1'))
        if share_ < 1:                                           # only the states that carry this share of the dual's mass; the others LETTER_REST
            m_ = np.bincount(3 * t1 + lab, np.where(live, first.reshape(-1), 0), 3 * K)[keys]
            is_, iv_ = iso(T, T, GS), iso(T, T, GF)
            m_ = m_ + m_[is_] + m_[iv_] + m_[is_[iv_]]           # alike on every orbit, so that the symmetries stay
            o_ = np.sort(m_)[::-1]
            least = o_[min(int(np.searchsorted(np.cumsum(o_), share_ * o_.sum())), len(o_) - 1)]
            heavy = m_ >= max(least, 1e-300)
            most = np.where(heavy, n_, int(os.environ.get('LETTER_REST', '2')))
            say(f'LETTER_SHARE {share_}: {int(heavy.sum())} of {len(T)} states carry it')
        T, o = with_letters(T, n_, most)
        say(f"LETTERS {os.environ['LETTERS']}: {len(old)} -> {len(T)} states")
        old = old[o]
        ok = T >= 0
        assert (old[T[ok]] == tab[old][ok]).all() and (ok == (tab[old] >= 0)).all()
    iso(T, T, GS), iso(T, T, GF)                                 # raises if a symmetry is lost
    np.savez_compressed(out, tab=T.astype(np.int32), old=old.astype(np.int32))
    say(f'wrote {out}: {len(T)} states over {len(np.unique(old))}')


if __name__ == '__main__':
    main()

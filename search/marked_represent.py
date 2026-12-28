"""A solved point over one marked table as the start over another one that does not refine it (2026-12-28, ROADMAP P.2, P.6): every state of the new table gets a representative of the old one.

Typical words of a row pair are drawn from the solved point: a walk on the old table that takes the letters with the mass that the multipliers give them.  Both tables run over the same words
(which silent steps they take depends on the word alone, search/marked_sea.py: drop_table); the representative of a new state is the old state of the same kind that is there most often at the same
column.  States that the walks never see get the state that the old table reaches from the representative of a neighbour, or any old state of their kind with the same last letters.
Nothing here is a proof or has to be one: phi(new state, letter) = phi(representative, letter) is a start, made odd under the flip; marked_rowgen.lift takes the map as T['old'].

usage: marked_represent.py OLD_GRAPH OLD_POINT.npz NEW_TABLE.npz OUT_TABLE.npz      env WALKS=1e6 LETTERS=400 SEED=1: the new table with the map in `old`"""
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_coarsen as MC          # noqa: E402
import marked_graph as MG            # noqa: E402

E, T0 = os.environ, time.time()
SILENT = (48, 51, 60)


def say(m):
    print(f'{m} ({time.time() - T0:.0f}s)', flush=True)


def words(T, mass, n, L, rng, burn=100):
    """n words of L letters: walks on the table that take letter g in state s with probability mass(s, g) / mass(s), from states by their mass; silent steps leave no letter"""
    p = np.where(T['tab'] >= 0, mass, 0.0)
    tot = p.sum(axis=1)
    cum = np.cumsum(p, axis=1) / np.maximum(tot, 1e-300)[:, None]
    cum[tot > 0, 63] = 1.0
    cum = cum.astype(np.float32)
    s = rng.choice(len(tot), size=n, p=tot / tot.sum())
    quiet = np.zeros(64, dtype=bool)
    W, at, lost, i = np.zeros((L + 2, n), dtype=np.uint8), np.full(n, -burn), 0, 0
    kind = T['kind']
    while at.min() < L:
        u = rng.random(n, dtype=np.float32)
        g = (cum[s] < u[:, None]).sum(axis=1).clip(0, 63)
        t = T['tab'][s, g]
        off = (t < 0) | (tot[np.maximum(t, 0)] <= 0)         # rounding, or a state without mass: begin again somewhere else (the word has a seam there)
        lost += int(off.sum())
        quiet = (kind[s] == 2) | ((kind[s] == 3) & (g == 48))
        k = np.flatnonzero(~quiet & ~off & (at >= 0) & (at < L))
        W[at[k], k] = g[k]
        at += ~quiet & ~off
        s = np.where(off, rng.integers(0, len(tot), n), t)
        j = np.flatnonzero(off)
        if len(j):
            s[j] = rng.choice(len(tot), size=len(j), p=tot / tot.sum())
        i += 1
    say(f'{n} words of {L} letters in {i} steps, {lost} new beginnings; {float((W[:L] >> 4 > 0).mean()):.4f} of the letters have a mark')
    return W


def run(T, e, nxt, s):
    """one letter (next letter with it) for every walker: (the state of every kind passed at this column or -1, the state after the letter).  nxt decides whether the sea is left."""
    tab, kind, n = T['tab'], T['kind'], len(s)
    seen = np.full((4, n), -1, dtype=np.int32)
    mark, soon = e >> 4 > 0, nxt >> 4 > 0
    for _ in range(3):
        k = kind[s]
        seen[k, np.arange(n)] = s
        g = np.where(k == 2, np.where(mark, 51, 60), np.where((k == 3) & soon & ~mark, 48, 255))
        go = g < 255
        if not go.any():
            break
        s = np.where(go, tab[s, g & 63], s)
    t = tab[s, e]
    return seen, t


def together(A, B, W, burn=100):
    """how often a state of B and one of A of the same kind are passed at the same column: sorted codes state(B) * len(A) + state(A), counts.  Walkers whose run a table rejects begin again."""
    L, n, KA = len(W) - 2, W.shape[1], len(A['tab'])
    a, b, cd, ct = np.zeros(n, dtype=np.int64), np.zeros(n, dtype=np.int64), np.zeros(0, dtype=np.int64), np.zeros(0, dtype=np.int64)
    age, part, bad = np.zeros(n, dtype=np.int64), [], 0
    for j in range(L - 1):
        e = np.where(age == 0, W[j] & 15, W[j])              # the first letter of a run: no marks
        sa, a = run(A, e, W[j + 1], a)
        sb, b = run(B, e, W[j + 1], b)
        ok = age >= burn
        for k in range(4):
            q = ok & (sa[k] >= 0) & (sb[k] >= 0)
            part.append(sb[k][q].astype(np.int64) * KA + sa[k][q])
        off = (a < 0) | (b < 0)
        bad += int(off.sum())
        a[off], b[off] = 0, 0
        age = np.where(off, 0, age + 1)
        if len(part) >= 80 or j == L - 2:
            u, c = np.unique(np.concatenate(part), return_counts=True)
            part = []
            cd, inv = np.unique(np.concatenate([cd, u]), return_inverse=True)
            ct = np.bincount(inv, np.concatenate([ct, c]), len(cd)).astype(np.int64)
    say(f'{int(ct.sum())} pairs of states at the same column, {len(cd)} different; {bad} runs were rejected and began again')
    return cd, ct


def represent(A, B, cd, ct, mass):
    """a state of A for every state of B"""
    KA, KB = len(A['tab']), len(B['tab'])
    b, a = cd // KA, cd % KA
    o = np.lexsort((ct, b))
    last = np.concatenate([b[o][1:] != b[o][:-1], [True]])
    rep = np.full(KB, -1, dtype=np.int64)
    rep[b[o[last]]] = a[o[last]]
    tot = np.bincount(b, ct, KB)
    say(f'{int((rep >= 0).sum())} of {KB} states were seen; the representative is there {ct[o[last]].sum() / ct.sum():.3f} of the time')
    mb, ma = MG.flip_map(B['tab']), MG.flip_map(A['tab'])
    # the flip of a state gets the flip of its representative; the one seen more often decides
    s = np.flatnonzero((mb >= 0) & (mb != np.arange(KB)) & (tot < tot[np.maximum(mb, 0)]) & (rep[np.maximum(mb, 0)] >= 0))
    r = ma[rep[mb[s]]]
    rep[s[r >= 0]] = r[r >= 0]
    same = lambda x, y: (A['kind'][x] == B['kind'][y]) & (A['last'][x] == B['last'][y])      # noqa: E731
    new, rounds = np.flatnonzero(rep >= 0), 0
    while len(new):
        t, l, g = B['tab'][new], rep[new], np.arange(64)
        u = A['tab'][l]
        e = np.where(u >= 0, u, 0)
        sea = A['tab'][e, 60]                                # the old table rejects the letter: one silent step brings it back into the sea
        u = np.where((u >= 0) & (A['kind'][e] == 2) & (B['kind'][np.maximum(t, 0)] == 3), sea, u)
        ok = (t >= 0) & (u >= 0)
        ok &= rep[np.maximum(t, 0)] < 0
        i, j = np.nonzero(ok)
        k = same(u[i, j], t[i, j])
        i, j = i[k], j[k]
        tt, f = np.unique(t[i, j], return_index=True)
        rep[tt] = u[i[f], j[f]]
        new, rounds = tt, rounds + 1
    left = np.flatnonzero(rep < 0)
    say(f'after {rounds} steps from neighbours {len(left)} states are left')
    if len(left):                                            # any state of the kind with the same last letters, the heaviest
        ka, kb = (T['kind'].astype(np.int64) << 32 | T['last'] for T in (A, B))
        o = np.lexsort((mass.sum(axis=1), ka))
        top = o[np.concatenate([ka[o][1:] != ka[o][:-1], [True]])]
        at = np.minimum(np.searchsorted(ka[top], kb[left]), len(top) - 1)
        hit = ka[top][at] == kb[left]
        rep[left[hit]] = top[at[hit]]
        rep[left[~hit]] = 0
        say(f'  {int(hit.sum())} by their last letters, {int((~hit).sum())} by none')
    return rep


def main():
    g, point, new, out = sys.argv[1:5]
    A, B, Z = dict(np.load(g + '.table.npz')), dict(np.load(new)), np.load(point)
    mass = MC.masses(g, MG.multipliers(Z), len(A['tab']), MG.flip_map(A['tab']))
    say(f'{len(A["tab"])} old states, {len(B["tab"])} new ones; mass in {int((mass.sum(axis=1) > 0).sum())} old states')
    W = words(A, mass, int(float(E.get('WALKS', '1e6'))), int(E.get('LETTERS', '400')), np.random.default_rng(int(E.get('SEED', '1'))))
    cd, ct = together(A, B, W)
    B['old'] = represent(A, B, cd, ct, mass).astype(np.int32)
    MG.save(B, out)
    say(f'saved {out}')


if __name__ == '__main__':
    main()

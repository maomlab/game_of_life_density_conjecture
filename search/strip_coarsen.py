"""Merge states whose memory does not pay (2026-12-26): the step back after a generous refinement (a letter for every state, a large split).

Two states with the same transition row (T[j1, g] = T[j2, g] for all g) differ only in something the automaton forgets with the next letter; states that know
their last n letters come in such families, one member per oldest letter.  Merging a family keeps the automaton deterministic and total as before, so the result
is sound whatever is merged; the potentials of the family have to agree afterwards.  What that costs is estimated from a solved round (SAVE= of
strip_implicit_lp.py with FAST=1): I(family) = sum over its states j and letters g of mass(j, g) |phi(j, g) - mean phi(., g)|, the mean weighted by the mass.
Families are merged whole, those with the least I per state saved first, until the share KEEP of all I would be touched or the share of states MAXMERGE.  The
symmetries carry families to families with the same I, so they survive.  Merging can make further rows equal: ROUNDS passes.

usage: strip_coarsen.py TABLE.npz CERT.npz OUT.npz KEEP [ROUNDS=1]      (KEEP=0.9: the merged families hold at most 10 % of the sum of I)
MERGE_ETA=0.02 (with CARRY): give up at most this share of the dual value of the solved point; 0: no cap (needed to merge a table whose value is 0).
TABLE_FORBID=w TABLE_WORDS='dir/split*.npz ...' (as for strip_bf_implicit.py): merge only states over the same state of D_w x the words, which the independent checker and the Lean export need.
OUT.npz: tab, old (the state itself: the warm start is the carried point below), fine (new state of each state of TABLE), phi and pmass of the merged states

With CARRY="EDGES CKPT NEW_EDGES NEW_CERT NEW_CKPT" the solved point goes along, as if the new table had been solved: NEW_EDGES is built (csrc/implicit_orbits.c, needs
BASE_CLASSES and SKEL_CLASSES), the multipliers of the merged rows are added up (exact: every constraint of the merged LP is a sum of constraints of the old one), h is the
smallest over the merged vertices (every row stays satisfied as far as the members' phi agree).  Then strip_implicit_lp.py with WARM=NEW_CERT:1 WARM_EDGES=NEW_EDGES
WARM_MU=NEW_CKPT LIFT_STEPS=0, or strip_letter_loop.py with these files as its seed."""
import os
import sys
import time

import numpy as np

from strip_marked import letter_perms, iso

GS, GF = letter_perms(16)
TINY = 1e-15                                      # where the dual has no mass the plain mean decides


def families(T, over=None):
    """Number of the class of equal rows per state (state 0 alone in its class); with over: of equal rows and equal over."""
    if over is not None:
        T = np.concatenate([T, over[:, None]], axis=1)
    v = np.ascontiguousarray(T.astype(np.int32)).view(np.dtype((np.void, 4 * T.shape[1]))).ravel()
    _, f = np.unique(v, return_inverse=True)
    f = f.ravel().astype(np.int64) + 1
    f[0] = 0
    return np.unique(f, return_inverse=True)[1].ravel()


def importance(f, phi, M):
    n = int(f.max()) + 1
    out = np.zeros(n)
    for g in range(16):
        m = M[:, g] + TINY
        mean = np.bincount(f, m * phi[:, g], n) / np.bincount(f, m, n)
        out += np.bincount(f, M[:, g] * np.abs(phi[:, g] - mean[f]), n)
    return out


def merge(T, lab):
    """The quotient by lab (states with equal labels have equal rows); reachable part, start = state 0.  Returns (table, representative old state, new number)."""
    _, rep, q = np.unique(lab, return_index=True, return_inverse=True)
    q = q.ravel()
    num = np.full(len(rep), -1, dtype=np.int64)
    num[q[0]] = 0
    rest = np.flatnonzero(num < 0)
    num[rest] = 1 + np.arange(len(rest))
    new = num[q]
    order = np.empty(len(rep), dtype=np.int64)
    order[num] = rep
    R = T[order]
    return np.where(R >= 0, new[np.maximum(R, 0)], -1), order, new


def main():
    t0 = time.time()
    say = lambda m: print(f'{m} ({time.time() - t0:.0f}s)', flush=True)   # noqa: E731
    z, c = np.load(sys.argv[1]), np.load(sys.argv[2])
    keep, rounds = float(sys.argv[4]), int(sys.argv[5]) if len(sys.argv) > 5 else 1
    T, phi, M = z['tab'].astype(np.int64), c['phi'].astype(np.float64), c['pmass'].astype(np.float64)
    K = len(T)
    ss, sv = iso(T, T, GS), iso(T, T, GF)
    ss, sv = np.where(ss < 0, np.arange(K), ss), np.where(sv < 0, np.arange(K), sv)
    M = M + M[ss][:, GS]
    M = (M + M[sv][:, GF]) / 4
    M /= M.sum()
    at, budget, spent, over = np.arange(K), None, 0.0, None
    if os.environ.get('TABLE_FORBID'):
        import strip_bf_implicit as B
        from gol_density import strips as S
        from strip_forbid import forbid_factor
        F = np.asarray(S.skeleton_table(forbid_factor(int(os.environ['TABLE_FORBID'])))).astype(np.int64)
        F = B.with_word_list(F, os.environ['TABLE_WORDS']) if os.environ.get('TABLE_WORDS') else F
        over = B.table_over(T, F)[0]
        say(f'the table lies over {len(F)} states of D_{os.environ["TABLE_FORBID"]} with the words; only states over the same one are merged')
    if os.environ.get('TIE_KEEP'):                                  # TIE_KEEP=x: the states with the share x of the mass keep the last w - 1 letters they know (all with 1: needed to solve the merged table as it is with the tie; the loop's next split gives the letters back)
        import strip_time_words
        v = strip_time_words.known_bits(T, int(os.environ['TIME_WIDTH']) - 1).reshape(K, -1)
        m = M.sum(axis=1)
        s_ = np.sort(m)[::-1]
        heavy = np.ones(K, dtype=bool) if float(os.environ['TIE_KEEP']) >= 1 else m >= max(s_[min(int(np.searchsorted(np.cumsum(s_), float(os.environ['TIE_KEEP']) * s_.sum())), K - 1)], 1e-300) * (1 - 1e-9)
        o_ = np.unique(np.ascontiguousarray(v).view(np.dtype((np.void, v.shape[1]))).ravel(), return_inverse=True)[1].ravel()
        o_ = np.where(heavy, o_ + 1, 0)
        over = o_ if over is None else np.unique(np.stack([over, o_]), axis=1, return_inverse=True)[1].ravel()
        say(f'TIE_KEEP {os.environ["TIE_KEEP"]}: {int(heavy.sum())} of {K} states keep the letters they know')
    for r in range(rounds):
        f = families(T, over)
        n = np.bincount(f)
        I = importance(f, phi, M)
        many = n > 1
        if budget is None:
            budget = (1 - keep) * float(I.sum())
            cap, ck = float(os.environ.get('MERGE_ETA', '0.02')), os.environ.get('CARRY', '').split()[1:2]
            if cap and ck:                                          # what a merge gives up is a loss of value: at most this share of the value itself (0: no cap)
                d = float(np.load(ck[0])['dual'])
                say(f'budget {budget:.2e}, at most {cap:g} x the dual value {d:.2e}')
                budget = min(budget, cap * max(d, 0.0))
        key = np.where(many, np.round(I / np.maximum(n - 1, 1), 15), np.inf)      # equal for images of a family up to rounding: ties are taken together below
        o = np.argsort(key, kind='stable')[:int(many.sum())]
        cum = np.cumsum(I[o])
        m = int(np.searchsorted(cum, budget * (r + 1) / rounds - spent, side='right'))      # each pass may use its part and what is left of the earlier ones
        cut = key[o[m - 1]] * (1 + 1e-9) if m else -1.0
        take = many & (key <= cut)
        # whole orbits only: a family is merged when all its images are
        for p in (ss, sv, ss[sv]):
            img = np.zeros(len(n), dtype=bool)
            img[f[p]] = take[f]
            take &= img
        spent += float(I[take].sum())
        say(f'round {r}: {len(T)} states, {int(many.sum())} families with {int(n[many].sum())} states, sum of I {I.sum():.3e}; merging {int(take.sum())} of them, '
            f'{int((n[take] - 1).sum())} states less, for {I[take].sum():.2e}')
        if r == 0:
            for x in (0.001, 0.01, 0.03, 0.1, 0.3):
                j = int(np.searchsorted(cum, x * I.sum()))
                say(f'  giving up {100 * x:g} % of I saves {int((n[o[:j]] - 1).sum()) / len(T):.3f} of the states')
        if not take.any():
            break
        lab = np.where(take[f], K + f, np.arange(len(T)))
        T2, order, new = merge(T, lab)
        # phi and mass of the merged states, to judge the next pass
        k2 = len(T2)
        M2 = np.stack([np.bincount(new, M[:, g], k2) for g in range(16)], axis=1)
        phi = np.stack([np.bincount(new, (M[:, g] + TINY) * phi[:, g], k2) / np.bincount(new, M[:, g] + TINY, k2) for g in range(16)], axis=1)
        T, M, at = T2, M2, new[at]
        over = over[order] if over is not None else None
        ss, sv = iso(T, T, GS), iso(T, T, GF)
        ss, sv = np.where(ss < 0, np.arange(k2), ss), np.where(sv < 0, np.arange(k2), sv)
    np.savez_compressed(sys.argv[3], tab=T.astype(np.int32), old=np.arange(len(T), dtype=np.int32), fine=at.astype(np.int32), phi=phi.astype(np.float32), pmass=M.astype(np.float32),
                        **{q: z[q] for q in z.files if q.startswith('words')})
    say(f'wrote {sys.argv[3]}: {K} -> {len(T)} states, {spent:.2e} of the importance given up')
    if os.environ.get('CARRY'):
        carry(T, at, phi, M, c, *os.environ['CARRY'].split(), say)


def letter_rows(first, c, v, l):
    """Row number of letter l at vertex v (rows of a vertex are sorted by letter), and whether it is there; binary search in all vertices at once."""
    lo, hi = first[v].copy(), first[v + 1].copy()
    end = hi.copy()
    while True:
        go = np.flatnonzero(lo < hi)
        if not len(go):
            break
        mid = (lo[go] + hi[go]) // 2
        less = c[mid] < l[go]
        lo[go], hi[go] = np.where(less, mid + 1, lo[go]), np.where(less, hi[go], mid)
    ok = lo < end
    ok[ok] = c[lo[ok]] == l[ok]
    return lo, ok


def carry(T, at, phi, M, c, pre, ck, new_pre, new_cert, new_ck, say):
    import strip_implicit_lp as L
    import strip_sym as SY
    W = L.read_classes(os.environ['BASE_CLASSES'])
    ed = L.edges(W, T, new_pre, mapped=True)                      # only rows with a multiplier are touched (a few per cent): 9 bytes a row of memory (2026-12-27; 57 before)
    k0, sig = ed['key'].astype(np.int64), np.fromfile(new_pre + '.sig', dtype=np.int32).astype(np.int64)
    first = np.concatenate([[0], np.cumsum(ed['deg'], dtype=np.int64)])
    say(f'merged table: {len(k0)} vertices, {len(ed["c"])} rows')
    q = np.fromfile(pre + '.key', dtype=np.uint64).astype(np.int64)
    X = np.int64(0x1FFFFFF)
    a, b, k, r = q >> 56, (q >> 50) & 63, at[(q >> 25) & X], at[q & X]
    cs, cf = np.array([SY.swap_col(d) for d in range(64)]), np.array([SY.flip_col(d) for d in range(64)])
    mk = lambda a, b, k, kk: (a << 56) | (b << 50) | (k << 25) | kk   # noqa: E731
    kc, el = mk(a, b, k, r), np.zeros(len(q), dtype=np.int8)       # the canonical image and the symmetry that leads to it
    for e, im in enumerate((mk(cs[a], cs[b], sig[k], sig[r]), mk(cf[a], cf[b], r, k), mk(cs[cf[a]], cs[cf[b]], sig[r], sig[k])), 1):
        el[im < kc] = e
        kc = np.minimum(kc, im)
    del a, b, k, r, q
    i = np.searchsorted(k0, kc)
    assert (k0[np.minimum(i, len(k0) - 1)] == kc).all(), 'a vertex has no image'
    deg = np.fromfile(pre + '.deg', dtype=np.uint8)
    zc = np.load(ck)
    mu = zc['mu']
    e = np.flatnonzero(mu > 0)
    mass = mu[e].astype(np.float64)
    del mu
    src = np.searchsorted(np.cumsum(deg, dtype=np.int64), e, side='right')
    c0 = np.memmap(pre + '.c', dtype=np.uint8, mode='r')
    cc = np.stack([np.arange(64), cs, cf, cs[cf]])[el[src], c0[e]]
    # the row (image vertex, image letter); at a vertex with symmetries of its own the letter may be listed by another image
    v0 = i[src]
    j, ok = letter_rows(first, ed['c'], v0, cc)
    bad = np.flatnonzero(~ok)
    for lp in (cs, cf, cs[cf]):                                     # tried in turn; right only for symmetries that keep the vertex, which the search itself tells
        if not len(bad):
            break
        v = v0[bad]
        kq = k0[v]
        A, B, Kk, Kr = kq >> 56, (kq >> 50) & 63, (kq >> 25) & X, kq & X
        im = mk(cs[A], cs[B], sig[Kk], sig[Kr]) if lp is cs else mk(cf[A], cf[B], Kr, Kk) if lp is cf else mk(cs[cf[A]], cs[cf[B]], sig[Kr], sig[Kk])
        jj, there = letter_rows(first, ed['c'], v, lp[cc[bad]])
        ok = (im == kq) & there
        j[bad[ok]] = jj[ok]
        bad = bad[~ok]
    say(f'{len(bad)} rows with a multiplier without an image, mass {mass[bad].sum():.2e}')
    mass[bad], j[bad] = 0, 0
    rows, at2 = np.unique(j, return_inverse=True)
    m2 = np.bincount(at2.ravel(), mass, len(rows))
    h = np.full(len(k0), np.inf)
    np.minimum.at(h, i, c['h'].astype(np.float64))
    lost = ~np.isfinite(h)
    h[lost] = c['h'].min()
    net = np.bincount(np.searchsorted(first, rows, side='right') - 1, m2, len(k0)) - np.bincount(ed['dst'][rows], m2, len(k0))
    say(f'multipliers: {mass.sum():.6f} on {len(e)} rows -> {m2.sum():.6f} on {int((m2 > 0).sum())}; largest imbalance at a vertex {np.abs(net).max():.1e}; {int(lost.sum())} vertices are new')
    full = np.zeros(len(ed['c']), dtype=np.float32)
    full[rows] = m2
    np.savez(new_cert, upside_down=True, eta=c['eta'], h=h.astype(np.float32), key=ed['key'], phi=phi.astype(np.float32), f=c['f'], W=c['W'], pmass=M.astype(np.float32),
             **{x: c[x] for x in ('u', 'theta', 'theta_id', 'theta_n') if x in c.files})      # the coupling in time does not depend on the table
    np.savez(new_ck, y=np.zeros(0), mu=full, **{x: zc[x] for x in ('iterations', 'omega', 'kkt', 'primal', 'dual')})


if __name__ == '__main__':
    main()

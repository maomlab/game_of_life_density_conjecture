"""Merge states whose memory does not pay (2026-12-26): the step back after a generous refinement (a letter for every state, a large split).

Two states with the same transition row (T[j1, g] = T[j2, g] for all g) differ only in something the automaton forgets with the next letter; states that know
their last n letters come in such families, one member per oldest letter.  Merging a family keeps the automaton deterministic and total as before, so the result
is sound whatever is merged; the potentials of the family have to agree afterwards.  What that costs is estimated from a solved round (SAVE= of
strip_implicit_lp.py with FAST=1): I(family) = sum over its states j and letters g of mass(j, g) |phi(j, g) - mean phi(., g)|, the mean weighted by the mass.
Families are merged whole, those with the least I per state saved first, until the share KEEP of all I would be touched or the share of states MAXMERGE.  The
symmetries carry families to families with the same I, so they survive.  Merging can make further rows equal: ROUNDS passes.

usage: strip_coarsen.py TABLE.npz CERT.npz OUT.npz KEEP [ROUNDS=1]      (KEEP=0.9: the merged families hold at most 10 % of the sum of I)
OUT.npz: tab, old (a state of the table under TABLE per new state, as strip_split.py: the warm start is the round before), fine (new state of each old one)"""
import sys
import time

import numpy as np

from strip_marked import letter_perms, iso

GS, GF = letter_perms(16)


def families(T):
    """Number of the class of equal rows per state (state 0 alone in its class)."""
    v = np.ascontiguousarray(T.astype(np.int32)).view(np.dtype((np.void, 4 * T.shape[1]))).ravel()
    _, f = np.unique(v, return_inverse=True)
    f = f.ravel().astype(np.int64) + 1
    f[0] = 0
    return np.unique(f, return_inverse=True)[1].ravel()


def importance(f, phi, M):
    n = int(f.max()) + 1
    out = np.zeros(n)
    for g in range(16):
        w = np.bincount(f, M[:, g], n)
        mean = np.bincount(f, M[:, g] * phi[:, g], n) / np.maximum(w, 1e-300)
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
    at, budget, spent = np.arange(K), None, 0.0
    for r in range(rounds):
        f = families(T)
        n = np.bincount(f)
        I = importance(f, phi, M)
        many = n > 1
        if budget is None:
            budget = (1 - keep) * float(I.sum())
        key = np.where(many, np.round(I / np.maximum(n - 1, 1), 15), np.inf)      # equal for images of a family up to rounding: ties are taken together below
        o = np.argsort(key, kind='stable')[:int(many.sum())]
        cum = np.cumsum(I[o])
        m = int(np.searchsorted(cum, budget - spent, side='right'))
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
        phi = np.stack([np.bincount(new, M[:, g] * phi[:, g], k2) for g in range(16)], axis=1) / np.maximum(M2, 1e-300)
        T, M, at = T2, M2, new[at]
        ss, sv = iso(T, T, GS), iso(T, T, GF)
        ss, sv = np.where(ss < 0, np.arange(k2), ss), np.where(sv < 0, np.arange(k2), sv)
    rep = np.zeros(len(T), dtype=np.int64)
    rep[at[::-1]] = np.arange(K)[::-1]
    old = z['old'][rep] if 'old' in z.files else rep
    np.savez_compressed(sys.argv[3], tab=T.astype(np.int32), old=old.astype(np.int32), fine=at.astype(np.int32), **{q: z[q] for q in z.files if q.startswith('words')})
    say(f'wrote {sys.argv[3]}: {K} -> {len(T)} states, {spent:.2e} of the importance given up')


if __name__ == '__main__':
    main()

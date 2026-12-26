"""Number the states of a table so that a step maps neighbours to neighbours (2026-12-26).

The vertices of the product graph are sorted by (a, b, k, q); the sweep of csrc/implicit_rows.cu reads and writes h at the targets.  If the states are
sorted by their last letter, then by the rank of the states before it, then k -> T[k, g] is close to increasing for each letter g, and the targets of
consecutive rows with the same letter are close to each other.  Ranks: the last letter, then repeatedly (last letter, mean rank of the predecessors).
Only a new numbering: the automaton, the LP and every certificate stay the same.  State 0 stays the start.
usage: strip_table_local.py IN.npz OUT.npz   (fields tab, old; others are copied)"""
import sys

import numpy as np


def local_order(tab, rounds=12):
    """order[i] = the old number of the new state i."""
    K, nl = tab.shape
    k, g = np.nonzero(tab >= 0)
    t = tab[k, g]
    last = np.full(K, -1, dtype=np.int64)
    last[t] = g                                                    # states that several letters enter: any one of them
    cnt = np.maximum(np.bincount(t, minlength=K), 1)
    rank = (last + 1).astype(np.float64)
    for _ in range(rounds):
        mean = np.bincount(t, rank[k], K) / cnt
        o = np.lexsort((mean, last))
        new = np.empty(K)
        new[o] = np.arange(K)
        if (new == rank).all():
            break
        rank = new
    o = np.argsort(rank, kind='stable')
    return np.concatenate([[0], o[o != 0]])


def renumber(tab, old=None):
    """(table, old) in the new numbering."""
    tab = np.asarray(tab)
    o = local_order(tab)
    inv = np.empty(len(o), dtype=np.int64)
    inv[o] = np.arange(len(o))
    T = tab[o]
    T = np.where(T >= 0, inv[np.maximum(T, 0)], -1).astype(np.int32)
    assert T.shape == tab.shape and o[0] == 0
    return T, (np.asarray(old)[o] if old is not None else o)


def main():
    z = np.load(sys.argv[1])
    T, old = renumber(z['tab'], z['old'] if 'old' in z.files else None)
    np.savez_compressed(sys.argv[2], tab=T, old=old.astype(np.int32), **{f: z[f] for f in z.files if f not in ('tab', 'old')})
    # how local a step is: the mean of |T[k+1, g] - T[k, g]| over neighbours with both steps, before and after
    for name, t in (('before', z['tab']), ('after', T)):
        a, b = t[:-1], t[1:]
        ok = (a >= 0) & (b >= 0)
        d = np.abs(a[ok].astype(np.int64) - b[ok])
        print(f'{name}: median step between images of neighbours {np.median(d):.0f}, share below 64: {(d < 64).mean():.3f}', flush=True)


if __name__ == '__main__':
    main()

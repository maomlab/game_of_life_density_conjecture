"""An explicit automaton with chosen forbidden words (hpc/tools/mixl.sh) in the form the Lean soundness proof needs (2026-12-25).

Like search/strip_table_split.py, but the pruning is D_w and the words of search/strip_words.py.  U rejects D_w^up's words and the chosen words
with no 1..3 rows above (of a word and its flip the one that dies sooner); the down factor is U on flipped letters, with the same numbers.  The table had its states without a future removed, so
where U and its flip both go on but the table does not, the product goes on in states "past the table" (old = -1, phi = 0); these must lie on no cycle.
Soundness in Lean: U against the two-row extension automaton of the window set, that against the one-row one, that against nothing
(StripRegular.SimCert three times; search/strip_lean_forbid_sound.py, field `chain`).

usage: python3 search/strip_table_split_words.py TABLE.npz CERT_exact.npz 'DIR/split*.npz' WIDTH OUT_TABLE.npz OUT_CERT.npz
CERT_exact: of search/strip_group_cert.py (phiD in the numbering of search/strip_table_renumber.py), or the .bound.npz of search/strip_fast_exact.py (field XD)."""
import glob
import os
import sys
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
from gol_density import strips as S               # noqa: E402
from strip_forbid import forbid_skeleton          # noqa: E402
from strip_table_genuine import ends              # noqa: E402
from strip_words import automaton                 # noqa: E402
from strip_words_recheck import flip              # noqa: E402

FL = np.array([((g & 5) << 1) | ((g >> 1) & 5) for g in range(16)])


def renumber(T):
    """States as first visited by skeleton_table, without the reject state; (table, old number)."""
    T = np.asarray(T).tolist()
    sk = S.Skeleton(lambda s, g: S.DEAD if s == S.DEAD or T[s][g] < 0 else T[s][g], 0, 'table')
    new = np.asarray(S.skeleton_table(sk)).astype(np.int64)
    old = np.array([-1 if s == S.DEAD else s for s in sk.states[:len(new)]], dtype=np.int64)
    return new, old


def dead_side(w):
    """The word or its flip, whichever has no k rows above for the smaller k <= 3; None: neither.  One of the two is enough: the down factor rejects the other."""
    for k in (1, 2, 3):
        for v in (w, flip(w)):
            if ends(v, k):
                return v
    return None


def reasons(w):
    """Why the word w has no 2 rows above although it has one: a set of words without ONE row above such that every row above w makes, with the outer row of w, a word that contains one of them.
    Breadth first over the row above, column by column; a row whose word already contains a reason is dropped."""
    out = set()
    while True:
        live = {(): ()}                                    # last two cells above and the last letters -> the word of (row above, outer row of w) read so far
        for j in range(len(w)):
            nxt = {}
            for key, p in live.items():
                for a in (0, 1, 4, 5):
                    q = p + (((w[j] & 5) << 1) | a,)
                    if j >= 2 and not fits(q[j - 2:j + 1], w[j - 2:j + 1]):
                        continue
                    if any(q[-len(r):] == r for r in out if len(r) <= len(q)):
                        continue
                    nxt[q] = q
            live = nxt
        if not live:
            return out
        q = min(live)
        n, i = min((n, i) for n in range(1, len(q) + 1) for i in range(len(q) - n + 1) if ends(q[i:i + n], 1))      # a shortest part that already has no row above
        out.add(q[i:i + n])


def fits(q, g):
    """Three columns of 3 rows, pairs q (outer) over g (inner), sharing a row: the middle cell obeys the rule in both directions."""
    rows = [[[(x >> (2 * t)) & 1 for x in q], [(x >> (2 * t + 1)) & 1 for x in q], [(x >> (2 * t + 1)) & 1 for x in g]] for t in (0, 1)]
    for t in (0, 1):
        n, me = sum(map(sum, rows[t])) - rows[t][1][1], rows[t][1][1]
        if int(n == 3 or (me and n == 2)) != rows[1 - t][1][1]:
            return False
    return True


def with_words(w, words):
    """D_w^up x "none of these words", states as first visited."""
    A, B = np.asarray(S.skeleton_table(forbid_skeleton(int(w), side='up'))).astype(np.int64), automaton(sorted(words))
    n, U, keys, num = len(B), [], [0], {0: 0}
    for k in keys:
        row = []
        for g in range(16):
            a, b = A[k // n, g], B[k % n, g]
            q = -1 if a < 0 or b < 0 else int(a * n + b)
            if q >= 0 and q not in num:
                num[q] = len(keys)
                keys.append(q)
            row.append(num.get(q, -1))
        U.append(row)
    return renumber(U)[0]


def rows_needed(v):
    return next(k for k in (1, 2, 3) if ends(v, k))


def same(z, y, phi, ph, k, k2):
    """The written certificate y read back with the reader of the checker and the exporter: the window weights of the original z, and the phi meant for each table."""
    import strip_bf_implicit as B
    W, D = z['W'].astype(np.int64), int(z['D'])
    assert int(y['D']) == D and np.array_equal(y['W'], W)
    p, q = B.coupled_weights(z, W, D, k), B.coupled_weights(y, W, D, k2)
    assert np.array_equal(p['WX'], q['WX']) and p['eta'] == q['eta'], 'other window weights than the certificate'
    a = p['phiD']
    assert np.array_equal(a[phi != 0], phi[phi != 0]) and np.array_equal(q['phiD'], ph), 'another phi than the certificate'
    print('the written certificate has the window weights and the phi of the original', flush=True)


def main():
    ft, fc, pat, w, ot, oc = sys.argv[1:7]
    T, z = np.load(ft)['tab'].astype(np.int64), np.load(fc)
    if 'XD' in z.files:                                    # a certificate of search/strip_fast_exact.py or strip_implicit_cert.py: phi by the table's own numbers
        kp = z['keys_phi'].astype(np.int64)
        phi = np.zeros(T.size, dtype=np.int64)
        phi[kp], rest = z['XD'][:len(kp)], z['XD'][len(kp):]
        assert len(rest) == len(z['names']) * len(z['Wg'])    # after phi: the coupling functions on the windows, which stay as they are
        phi = phi.reshape(T.shape)
    else:
        R, old = renumber(T)
        assert R.shape == z['phiD'].shape
        phi = np.zeros_like(z['phiD'], shape=T.shape)
        phi[old[old >= 0]] = z['phiD'][old >= 0]
    phi[T < 0] = 0
    words = {tuple(int(g) for g in v if g >= 0) for f in glob.glob(pat) for y in [np.load(f)] if 'words' in y.files for v in y['words']} - {()}
    reps = sorted({min(v, flip(v)) for v in words})
    with Pool(int(os.environ.get('OMP_NUM_THREADS', '4'))) as pool:
        up = pool.map(dead_side, reps, 1)
    assert all(v is not None for v in up), 'a word that can be continued on both sides'
    up = sorted(up)
    with Pool(int(os.environ.get('OMP_NUM_THREADS', '4'))) as pool:
        rows = pool.map(rows_needed, up, 8)
    # what the Lean proof needs below U (search/strip_lean_forbid_sound.py): nothing if every word dies with one row above, an automaton V of words that do if some need two,
    # and for three the extension automaton of two rows (large)
    V = None
    if max(rows) == 2:
        two = [v for v, k in zip(up, rows) if k == 2]
        with Pool(int(os.environ.get('OMP_NUM_THREADS', '4'))) as pool:
            low = set().union(*pool.map(reasons, two, 1))
        V = with_words(w, low)
        print(f'{len(two)} words need two rows; {len(low)} words without one row above explain them; V {len(V)} states', flush=True)
    U = with_words(w, up)
    nu, past = len(U), len(T)
    print(f'{len(words)} words, {len(up)} with no rows above; U {nu} states', flush=True)
    T2 = np.vstack([np.where(T < 0, past, T), np.full((1, 16), past)])
    enc = lambda t, u, d: (t * nu + u) * nu + d   # noqa: E731
    front = seen = np.array([0], dtype=np.int64)
    while len(front):
        t, u, d = front // nu // nu, front // nu % nu, front % nu
        a, b = U[u], U[d][:, FL]
        k = enc(T2[t], a, b)[(a >= 0) & (b >= 0)]
        front = np.setdiff1d(k, seen)
        seen = np.union1d(seen, front)
    t, u, d = seen // nu // nu, seen // nu % nu, seen % nu
    a, b = U[u], U[d][:, FL]
    go = (a >= 0) & (b >= 0)
    nx = np.where(go, enc(T2[t], np.maximum(a, 0), np.maximum(b, 0)), 0)
    tab = np.where(go, np.searchsorted(seen, nx), -1)
    assert seen[0] == 0 and (seen[tab][go] == nx[go]).all()
    p = t == past
    live = p.copy()                                        # past the table: remove what has no step among itself, until nothing is left
    while live.any():
        keep = live & (np.where(tab >= 0, live[np.maximum(tab, 0)], False)).any(axis=1)
        assert (keep != live).any(), 'a cycle past the table'
        live = keep
    print(f'product: {len(seen)} states over {len(np.unique(t[~p]))} of {len(T)}, {int(p.sum())} past the table; the table went on at '
          f'{int((~go & ~p[:, None] & (T2[t] != past)).sum())} steps that a factor forbids')
    np.savez(ot, tab=tab.astype(np.int32), old=np.where(p, -1, t).astype(np.int32), up=u.astype(np.int32), dn=d.astype(np.int32),
                        U=U.astype(np.int32), width=int(w), layers=max(rows) - 1, **({} if V is None else {'V': V.astype(np.int32)}))
    ph = np.where(p[:, None], 0, np.vstack([phi, np.zeros((1, 16), dtype=phi.dtype)])[t])
    ph[~go | (T2[t] == past)] = 0
    if 'XD' in z.files:
        k2 = np.flatnonzero(ph)
        np.savez(oc, **{k: z[k] for k in z.files if k not in ('XD', 'keys_phi', 'forbid', 'forbid_split')}, XD=np.concatenate([ph.ravel()[k2], rest]), keys_phi=k2, forbid=int(w), forbid_split=1)
        same(z, np.load(oc), phi, ph, len(T), len(tab))
    else:
        np.savez(oc, **{k: z[k] for k in z.files if k not in ('phiD', 'T')}, phiD=ph)


if __name__ == '__main__':
    main()

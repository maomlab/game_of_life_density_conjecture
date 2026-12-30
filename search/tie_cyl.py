"""Every configuration of vertical period n, of any length, against a tie in time (2026-12-30, ROADMAP H.7): longest paths over the columns of x on a card (csrc/tie_cyl.cu), by turns with an LP for the tie.
A tie for which the paths settle proves, for the vertical period n and up to EPS: the mean of e = x + F(x) - 1 + Theta(x, F(x)) - Theta(F(x), F(F(x))) is at most EPS on every configuration, periodic
along the strip or not; the terms of the tie cancel over time, so the long-time density is at most 1/2 + EPS / 2.  A mixture of patterns that no tie of the family survives refutes the family.

usage: tie_cyl.py DIR THETA|zero PERIODS ROUNDS [LIB.npz ...]     PERIODS: 3,4,5; THETA: 2^18 doubles by x | y << 9; patterns in DIR/rows.npz (goes on from there), DIR/theta, DIR/log, DIR/refuted.json
env TIE (families of search/tie_real.py; sym with EPS=0: the bound is exactly 1/2; block: states of 4 columns, n <= 7; others: of 6 columns, n <= 5), EPS (1e-5), SWEEPS (4000), GPU_LOCK"""
import ctypes
import fcntl
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tie_real as TR             # noqa: E402

ROOT, E, ONE = TR.ROOT, os.environ, 1 << 20


class Cylinder:
    def __init__(self, n, theta, block):
        """theta: 2^18 doubles; block: it depends on the 3 x 3 block of x alone"""
        self.n, self.k, self.S = n, 4 if block else 6, 1 << n
        self.T = np.round(np.asarray(theta) * ONE).astype(np.int64)
        self.lib = ctypes.CDLL(os.path.join(ROOT, 'bin', 'libtie_cyl.so'))
        t = self.T.astype(np.int32)
        assert np.abs(self.T).max() < 1 << 27 and not (block and (t.reshape(512, 512) != t[None, :512]).any())
        for _ in range(30):
            rc = self.lib.cyl_setup(n, 0 if block else 1, t.ctypes.data_as(ctypes.c_void_p))
            if rc != 46:                                     # 46: the program that had the card before is still leaving it
                break
            time.sleep(2)
        assert rc == 0, rc
        c = np.arange(self.S)
        self.bit = (c[:, None] >> np.arange(n)) & 1          # column code -> cells

    def sweep(self, k, eps):
        ch, top = ctypes.c_ulonglong(), ctypes.c_int()
        assert self.lib.cyl_sweep(k, eps, ctypes.byref(ch), ctypes.byref(top)) == 0
        return ch.value, top.value

    def potentials(self):
        V = np.empty(1 << self.k * self.n, dtype=np.int32)
        assert self.lib.cyl_get(V.ctypes.data_as(ctypes.c_void_p)) == 0
        return V

    def e(self, cols):
        """2^20 e of the middle column, summed over it; cols: arrays of 5 (7) columns, any shape"""
        X = np.stack([self.bit[c] for c in cols], axis=-1).astype(np.int8)      # ..., row, column

        def life(X):
            q = sum(np.roll(X, i, -2) for i in (-1, 0, 1))
            s = q[..., :-2] + q[..., 1:-1] + q[..., 2:]
            m = X[..., 1:-1]
            return ((s == 3) | ((m == 1) & (s == 4))).astype(np.int8)

        def code(X, at):
            return sum(np.roll(X[..., at + c - 1], 1 - r, -1).astype(np.int64) << (3 * r + c) for r in range(3) for c in range(3))
        Y = life(X)
        a, b = code(X, len(cols) // 2), code(Y, len(cols) // 2 - 1)
        if self.k == 4:
            tie = self.T[a] - self.T[b]
        else:
            z = code(life(Y), len(cols) // 2 - 2)
            tie = self.T[a | b << 9] - self.T[b | z << 9]
        return (ONE * (X[..., len(cols) // 2].astype(np.int64) + Y[..., len(cols) // 2 - 1] - 1) + tie).sum(-1)

    def cycles(self, V, eps, starts=512, steps=600):
        """cycles that the best predecessors run into, from the highest states and from random ones that have risen: lists of columns (left to right), with the gain a turn"""
        n, k, S = self.n, self.k, self.S
        hi = np.flatnonzero(V >= max(1, np.partition(V[::max(1, len(V) >> 22)], -64)[-64]))[:starts // 2]
        up = np.random.default_rng(1).integers(0, len(V), 64 * starts)
        s = np.unique(np.concatenate([hi, up[V[up] > 0][:starts]])).astype(np.int64)
        path, c1 = [s], np.arange(S)
        for _ in range(steps):
            cols = [(s >> n * (k - 1 - i)) & (S - 1) for i in range(k)]
            p = (c1[:, None] << n * (k - 1)) | (s >> n)[None, :]
            g = V[p] + self.e([np.broadcast_to(c1[:, None], p.shape)] + [np.broadcast_to(c, p.shape) for c in cols]) - eps
            s = p[g.argmax(0), np.arange(len(s))]
            path.append(s)
        P, out = np.stack(path), {}
        for j in range(P.shape[1]):
            q = P[::-1, j]                                   # left to right
            r = np.flatnonzero(q[1:] == q[0])
            if len(r):
                c = (q[1:r[0] + 2] & (S - 1)).tolist()
                m = min(range(len(c)), key=lambda i: c[i:] + c[:i])
                out[tuple(c[m:] + c[:m])] = None
        return [np.array([self.bit[x] for x in c], dtype=np.int8).T for c in out]


class Library:
    def __init__(self, D, cls):
        self.D, self.cls, self.c, self.M, self.x, self.seen = D, cls, [], [], [], set()

    def add(self, X):
        """patterns on one plain torus; the number of new rows"""
        c, d = TR.rows(X, self.cls)
        N, n = X[0].size, 0
        for i in range(len(X)):
            a = d[i]
            k = (c[i] / N, (a.indices.tobytes(), np.round(a.data / N, 12).tobytes()))
            if (c[i] or a.nnz) and k not in self.seen:
                self.seen.add(k)
                self.c.append(c[i] / N), self.M.append(a / N), self.x.append(X[i])
                n += 1
        return n

    def load(self, f):
        L = np.load(f)
        for g in L.files:
            R, C = map(int, g.split('_'))
            X = np.unpackbits(L[g], axis=1, count=R * C).reshape(-1, R, C).astype(np.int8)
            for i in range(0, len(X), 500):
                self.add(X[i:i + 500])

    def save(self):
        by = {}
        for x in self.x:
            by.setdefault(x.shape, []).append(x.ravel())
        np.savez_compressed(f'{self.D}/rows.tmp.npz', **{f'{R}_{C}': np.packbits(np.array(v, dtype=np.uint8), axis=1) for (R, C), v in by.items()})
        os.replace(f'{self.D}/rows.tmp.npz', f'{self.D}/rows.npz')

    def tie(self, box, room):
        """v (the least largest mean over the patterns), weights of the patterns, and a tie with that v that leaves as many patterns as possible a slack of up to `room`"""
        from scipy.optimize import linprog
        D, c = sp.vstack(self.M).tocsr(), np.array(self.c)
        use = np.unique(D.indices)
        A, m, n = D[:, use].tocsr(), len(use), len(c)
        r = linprog(np.concatenate([[1.0], np.zeros(m)]), A_ub=sp.hstack([-np.ones((n, 1)), A]).tocsr(), b_ub=-c, bounds=[(0, None)] + [(-box, box)] * m, method='highs')
        assert r.status == 0, r.message
        v, w = float(r.x[0]), -r.ineqlin.marginals
        q = linprog(np.concatenate([np.zeros(m), -np.ones(n)]), A_ub=sp.hstack([A, sp.eye(n)]).tocsr(), b_ub=v + 1e-9 - c, bounds=[(-box, box)] * m + [(0, room)] * n, method='highs')
        t = np.zeros(TR.W)
        t[use] = q.x[:m] if q.status == 0 else r.x[1:]
        s = q.x[m:] if q.status == 0 else np.zeros(n)
        return v, w, t[self.cls], float((s < 1e-7).mean()), float(np.abs(A.T @ w).sum())


def main():
    D, start, periods, most = sys.argv[1], sys.argv[2], [int(x) for x in sys.argv[3].split(',')], int(sys.argv[4])
    os.makedirs(D, exist_ok=True)
    t0, log, eps = time.time(), open(f'{D}/log', 'a'), float(E.get('EPS', '1e-5'))

    def say(m):
        print(f'{time.strftime("%H:%M:%S")} {m} ({time.time() - t0:.0f}s)', file=log, flush=True)
    block, cls = E.get('TIE', '') in ('block', 'edge', 'x'), TR.classes()
    if block:                                                # every class by the block of x alone
        assert (cls.reshape(512, 512) == cls[None, :512]).all()
    L = Library(D, cls)
    for f in ([f'{D}/rows.npz'] if os.path.exists(f'{D}/rows.npz') else []) + sys.argv[5:]:
        L.load(f)
    say(f"family '{E.get('TIE', '')}', {len(np.unique(cls))} classes, vertical periods {periods}, eps {eps:g}: {len(L.c)} patterns to begin with")
    good, k = 0, 0
    lock = open(E.get('GPU_LOCK', f'{D}/lock'), 'a')
    while good < len(periods):
        if k == most:
            return say('no more rounds')
        if L.c and k and start != 'zero':                    # the tie nearest to the start
            v, d, w, far = TR.solve(np.array(L.c), sp.vstack(L.M).tocsr(), first, float(E.get('BOX', '3')), float(E.get('ROOM', '0.003')))
            t, bal = d[cls], float(np.abs(sp.vstack(L.M).tocsr().T @ w).sum())
            say(f'round {k}: {len(L.c)} patterns, v = {v:.7f}, the tie moved by at most {far:.4f}')
        elif L.c and start == 'zero':
            v, w, t, tight, bal = L.tie(float(E.get('BOX', '3')), float(E.get('ROOM', '0.003')))
            say(f'round {k}: {len(L.c)} patterns, v = {v:.7f}, {tight:.3f} of them without slack')
        else:
            v, t = 0.0, np.zeros(TR.W) if start == 'zero' else np.fromfile(start)
            first = t
        if L.c:
            L.save()
            if v > max(1e-6, eps):
                on = np.flatnonzero(w > 1e-10)
                json.dump(dict(tie=E.get('TIE', ''), v=v, balance=bal, w=[float(x) for x in w[on]], x=[[''.join(map(str, r)) for r in L.x[i]] for i in on]), open(f'{D}/refuted.json', 'w'), indent=1)
                return say(f'{"REFUTED (floating point)" if bal < 1e-9 else "no tie within BOX"}: {len(on)} patterns, |sum w d| {bal:.1e}')
        t.tofile(f'{D}/theta')
        k, new = k + 1, 0
        for i in range(len(periods)):                        # the period that broke the last tie first
            n = periods[0]
            fcntl.flock(lock, fcntl.LOCK_EX)
            C, e, done, wait = Cylinder(n, t, block), int(np.ceil(eps * ONE * n)), 0, 32
            while done < int(E.get('SWEEPS', '4000')):
                ch, top = C.sweep(wait, e)
                done += wait
                if not ch:
                    break
                V = C.potentials()
                X = [x for x in C.cycles(V, e, *(int(q) for q in E.get('FOLLOW', '1024,200').split(',')))]
                for x in X:
                    x = np.tile(x, (1, -(-3 // x.shape[1])))
                    c, d = TR.rows(x[None], cls)
                    if (c[0] + (d @ t)[0]) / x.size > max(0.5 * eps, 1e-8):         # counted again by other code; its next generations are patterns too
                        new += L.add(TR.orbits(x[None], 8))
                if new:
                    break
                wait = min(2 * wait, 512)
            C.lib.cyl_leave()                                # other programs want the card
            fcntl.flock(lock, fcntl.LOCK_UN)
            if new:
                say(f'  vertical period {n}: not settled after {done} sweeps ({ch} states rising, highest {top / ONE:.3f}); {new} new patterns of {len(X)} cycles')
                good = 0
                break
            if ch:
                return say(f'  vertical period {n}: not settled after {done} sweeps ({ch} states rising, highest {top / ONE:.3f}), and no cycle found')
            say(f'  vertical period {n}: HOLDS for this tie up to {eps:g} ({done} sweeps, highest {top / ONE:.3f})')
            good += 1
            periods = periods[1:] + periods[:1]
            if good == len(periods):
                break
    say(f'HOLDS for the vertical periods {sorted(periods)}, all lengths, one tie')


if __name__ == '__main__':
    main()

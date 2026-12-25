"""Refinement of the truncated cascade (2026-12-25): which runs of a LARGER cascade would the dual of the current LP visit?

The dual of the strip LP is a stationary Markov chain on the vertices (last two columns, top state, bottom state).  This
samples long strips from it, reads their top and bottom row-pair words with the cascade of any class set and depth (its
components are read side by side, so the joint cascade is never built), and lists the run prefixes that occur with at
least the threshold's frequency: the lists of CASCADE_KEEP.  Choosing the lists needs no care for soundness.

usage: BASE_CLASSES= NEW_CLASSES= NEW_DEPTH= [WALKERS=200000] [STEPS=100] [BURN=96] [UNION=old.npz (same classes)] [SEED=0] [LIST_FROM=2 (depth 1 kept in full; 1: listed too)] [MARKS=classes.json (strip_marked.py), FORGET=0.04 (rate at which the marked component is set back while sampling)] [CASCADE_DEEP=, CASCADE_PARTS= (strip_cascade_skel.cascade_parts)]
       python3 search/strip_refine.py EDGES_PREFIX POINT.npz OUT THRESHOLD ...
       (EDGES= and CKPT= of a finished strip_implicit_lp.py run with EXT=0; writes OUT_<threshold>.npz)
"""
import os
import sys
import time

import numpy as np

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path[:0] = [os.path.join(ROOT, 'src'), os.path.join(ROOT, 'search')]
import strip_implicit_lp as L                                      # noqa: E402
from strip_marked import Components, Lists                                # noqa: E402
import strip_sym as SY                                             # noqa: E402
from gol_density import strips as S                                # noqa: E402


class Walk:
    def __init__(self, prefix, mu, n, rng, marks=None):
        rd = lambda e, dt: np.fromfile(f'{prefix}.{e}', dtype=dt)   # noqa: E731
        self.key, deg, self.c = rd('key', np.uint64), rd('deg', np.uint8).astype(np.int64), rd('c', np.uint8)
        K = int(np.fromfile(prefix + '.tab', dtype=np.int32, count=1)[0])
        self.tab = np.fromfile(prefix + '.tab', dtype=np.int32, offset=4).reshape(K, -1).astype(np.int64)
        self.nl = self.tab.shape[1]                    # 64: the solved LP was marked, its edges carry the guessed marks
        self.out = np.zeros(1 << 18, dtype=np.int64)   # windows outside the marking set
        if marks is not None:
            G = set(int(w) for w in marks)
            for w in map(int, L.read_classes(os.environ['BASE_CLASSES'])):
                a, b, c = S.window_letters(w)
                self.out[(a << 12) | (b << 6) | c] = w not in G
        self.sig = rd('sig', np.int32).astype(np.int64)
        self.order = np.argsort(self.key)
        self.skey = self.key[self.order]
        self.cum = np.concatenate([[0.0], np.cumsum(np.maximum(mu, 0), dtype=np.float64)])
        self.e = np.concatenate([[0], np.cumsum(deg)])
        self.src = None
        T, B = S._topbot()
        self.top, self.bot = np.asarray(T, dtype=np.int64), np.array([SY.flip_pair(int(g)) for g in B], dtype=np.int64)
        self.cs, self.cf = np.array([SY.swap_col(d) for d in range(64)]), np.array([SY.flip_col(d) for d in range(64)])
        self.rng, self.n = rng, n
        self.v = np.empty((4, n), dtype=np.int64)
        self.fresh(np.arange(n))

    def image(self, el, a, b, p, q):
        s, f = (el & 1) > 0, (el & 2) > 0
        a, b = np.where(f, self.cf[a], a), np.where(f, self.cf[b], b)
        p, q = np.where(f, q, p), np.where(f, p, q)
        return np.where(s, self.cs[a], a), np.where(s, self.cs[b], b), np.where(s, self.sig[p], p), np.where(s, self.sig[q], q)

    def fresh(self, at):
        r = np.searchsorted(self.cum, self.rng.random(len(at)) * self.cum[-1], side='right') - 1
        i = np.searchsorted(self.e, r, side='right') - 1
        k = self.key[i]
        g = lambda s, m: ((k >> np.uint64(s)) & np.uint64(m)).astype(np.int64)   # noqa: E731
        self.v[:, at] = np.stack(self.image(self.rng.integers(0, 4, len(at)), g(56, 63), g(50, 63), g(25, 0x1FFFFFF), g(0, 0x1FFFFFF)))

    def step(self):
        """One column: (top letter, bottom letter read upside down, walkers that were restarted before the step).  The letters
        have the window's own mark as nu, and the guessed mark of the row above / below as mu if the LP was marked."""
        for turn in range(20):
            im = [self.image(np.full(self.n, el), *self.v) for el in range(4)]
            ks = np.stack([(a.astype(np.uint64) << np.uint64(56)) | (b.astype(np.uint64) << np.uint64(50)) | (p.astype(np.uint64) << np.uint64(25)) | q.astype(np.uint64)
                           for a, b, p, q in im])
            el = ks.argmin(axis=0)
            k = ks[el, np.arange(self.n)]
            i = np.minimum(np.searchsorted(self.skey, k), len(self.skey) - 1)
            assert (self.skey[i] == k).all()
            i = self.order[i]
            lo, hi = self.cum[self.e[i]], self.cum[self.e[i + 1]]
            bad = hi - lo <= 1e-12 * self.cum[-1]
            if turn == 0:
                new = bad
            if not bad.any():
                break
            new = new | bad
            self.fresh(np.flatnonzero(bad))
        r = np.minimum(np.searchsorted(self.cum, lo + self.rng.random(self.n) * (hi - lo), side='right') - 1, self.e[i + 1] - 1)
        c = self.c[r].astype(np.int64)
        mp, mq = (c >> 6) & 1, c >> 7
        mp, mq, c = np.where(el & 2, mq, mp), np.where(el & 2, mp, mq), c & 63
        c = np.where(el & 2, self.cf[c], c)
        c = np.where(el & 1, self.cs[c], c)
        a, b, p, q = self.v
        own = self.out[(a << 12) | (b << 6) | c] << 5
        gt, gb = self.top[c] | (mp << 4) | own, self.bot[c] | (mq << 4) | own
        p, q = self.tab[p, gt % self.nl], self.tab[q, gb % self.nl]
        assert (p >= 0).all() and (q >= 0).all()
        self.v = np.stack([b, c, p, q])
        return gt, gb, new


def main():
    prefix, point, out = sys.argv[1:4]
    t0 = time.time()
    say = lambda m: print(f'{m} ({time.time() - t0:.0f}s)', flush=True)   # noqa: E731
    depth, n = int(os.environ['NEW_DEPTH']), int(os.environ.get('WALKERS', '200000'))
    steps, burn = int(os.environ.get('STEPS', '100')), int(os.environ.get('BURN', '96'))
    marks = L.read_classes(os.environ['MARKS']) if os.environ.get('MARKS') else None
    C = Components(L.read_classes(os.environ['NEW_CLASSES']), depth, marks)
    depth = C.n                                        # with MARKS the marked pair is one more component
    say(f'cascade components (up): {[len(T) for T in C.U]} states')
    w = Walk(prefix, np.load(point)['mu'], n, np.random.default_rng(int(os.environ.get('SEED', '0'))), marks)
    st = [np.zeros((n, 2 * depth), dtype=np.int64) for _ in range(2)]
    age, got, lost, stuck = np.zeros(n, dtype=np.int64), [], 0, 0
    # the marked component never restarts by itself, so its states after a start (where the lists put it back) are only
    # seen if some walkers forget: without them it is never awake (units 246, 247)
    forget, tape = float(os.environ.get('FORGET', '0.04')) if C.marked else 0.0, []
    rf = np.random.default_rng(int(os.environ.get('SEED', '0')) + 77)
    for t in range(steps + burn):
        gt, gb, new = w.step()
        lost += int(new.sum())
        age[new] = 0
        lets = []
        for x, g in zip(st, (gt, gb)):
            x[new] = 0
            if forget:
                x[rf.random(n) < forget, -2:] = 0
            if C.marked and (w.nl == 16 or os.environ.get('GUESS')):   # an unmarked LP (GUESS=1: or one whose marks were off):
                y = x[:, -2]                                           # guess "inside" whenever a row allows it
                g = g & ~16 | ((C.U[-1][y, g & 15] < 0).astype(np.int64) << 4)
            dead = C.step(x, g)
            stuck += int((dead & (age > burn)).sum())
            lets.append(g)
        age += 1
        if C.marked:
            tape.append((new, lets))
        if t >= burn:
            ok = age > burn
            got += [x[ok].astype(np.int32) for x in st]
    x = np.concatenate(got)
    say(f'{len(x)} runs sampled; {lost} walkers restarted at vertices without mass' + (f'; marks without a row in {stuck / max(1, len(x)):.5f} of the steps' if C.marked else ''))
    # prefix by prefix: number the distinct prefixes, then average their frequencies over the four symmetries
    pid, counts, old = np.zeros(len(x), dtype=np.int64), {}, np.load(os.environ['UNION']) if os.environ.get('UNION') else None
    for j in range(1, depth + 1):
        nu, nd = len(C.U[j - 1]), len(C.D[j - 1])
        code = pid * (nu * nd) + x[:, 2 * j - 2].astype(np.int64) * nd + x[:, 2 * j - 1]
        assert (pid.max() + 1) * float(nu * nd) < 2**63
        _, first, pid, cnt = np.unique(code, return_index=True, return_inverse=True, return_counts=True)
        pid = pid.ravel()
        im = np.concatenate(C.images(x[first][:, :2 * j].astype(np.int64)))
        u, i = np.unique(im, axis=0, return_inverse=True)
        counts[j] = (u.astype(np.int32), np.bincount(i.ravel(), np.tile(cnt, 4)) / (4 * len(x)))
        say(f'depth {j}: {len(u)} prefixes seen')
    for thr in map(float, sys.argv[4:]):
        d = {}
        for j in range(int(os.environ.get('LIST_FROM', '2')), depth + 1):
            u, m = counts[j]
            k = u[m >= thr]
            msg = f'threshold {thr:g}, depth {j}: {len(k)} prefixes, mass {m[m >= thr].sum():.5f}'
            if old is not None and f'keep_{j}' in old.files:
                k = np.unique(np.concatenate([k, old[f'keep_{j}']]), axis=0)
                msg += f'; with the old ones {len(k)}'
            d[f'keep_{j}'] = k
            say(msg)
        np.savez(f'{out}_{thr:g}.npz', **d)
        if C.marked:                                   # replay the walkers through the truncated skeleton
            Ls, st, tot, awake, cuts = Lists(C, dict(d, **{f'keep_{j}': counts[j][0] for j in range(1, depth + 1) if f'keep_{j}' not in d})), [np.zeros((n, 2 * depth), dtype=np.int64) for _ in range(2)], 0, 0, 0
            for t, (new, lets) in enumerate(tape):
                for x, g in zip(st, lets):
                    x[new] = 0
                    C.step(x, g)
                    on = (x[:, -2:] != 0).any(axis=1)
                    Ls.cut(x)
                    if t >= burn:
                        now = (x[:, -2:] != 0).any(axis=1)
                        tot, awake, cuts = tot + n, awake + int(now.sum()), cuts + int((on & ~now).sum())
            say(f'threshold {thr:g}: marked component awake in {awake / tot:.4f} of the steps, cut in {cuts / tot:.4f}')
            assert awake > 0, 'the marked component never wakes: these lists switch the marks off'


if __name__ == '__main__':
    main()

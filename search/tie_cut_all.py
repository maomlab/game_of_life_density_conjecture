"""As search/tie_cut.py for any family of ties on 3 x 3 windows (TIE of search/tie_real.py; '' = every function of the window (x, F(x)), the Theta of the marked programme): an LP over real patterns by turns with
complete enumeration on small tori (csrc/tie_all.c, also with a shift) and annealing on a card (2026-12-29, ROADMAP H.6).

usage: tie_cut_all.py DIR THETA|zero ROUNDS [LIB.npz ...]     THETA: the start, 2^18 doubles; the LP takes the tie nearest to it.  DIR/rows.npz (patterns, goes on from there), DIR/theta, DIR/log, DIR/refuted.json
env TIE, LARGEST (28), KEEP (200 patterns a torus), BOX, GPU_LOCK, BIG, SWEEPS, QUIET (12), ONLY_SMALL=1 (no annealing)"""
import fcntl
import json
import os
import subprocess
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tie_real as TR             # noqa: E402

ROOT, E, D = TR.ROOT, os.environ, sys.argv[1]


def plain(R, C, s, bits):
    """a pattern on a torus that closes with the shift s, written out on a plain one"""
    n = next(k for k in range(1, C + 1) if k * s % C == 0)
    return np.array([[bits[r % R * C + (c + s * (r // R)) % C] for c in range(C)] for r in range(n * R)], dtype=np.int8)


def main():
    os.makedirs(D, exist_ok=True)
    t0, log = time.time(), open(f'{D}/log', 'a')

    def say(m):
        print(f'{time.strftime("%H:%M:%S")} {m} ({time.time() - t0:.0f}s)', file=log, flush=True)
    start, cls = np.zeros(TR.W) if sys.argv[2] == 'zero' else np.fromfile(sys.argv[2]), TR.classes()
    cs, M, pats, seen = [], [], [], set()

    def add(X):
        """patterns on one plain torus; those with a new row stay"""
        c, d = TR.rows(X, cls)
        N, n = X[0].size, 0
        for i in range(len(X)):
            a = d[i]
            k = (int(c[i]), N, a.indices.tobytes(), a.data.tobytes())
            if (c[i] or a.nnz) and k not in seen:
                seen.add(k)
                cs.append(c[i] / N)
                M.append(a / N)
                pats.append(X[i])
                n += 1
        return n

    def keep():
        by = {}
        for x in pats:
            by.setdefault(x.shape, []).append(x.ravel())
        np.savez_compressed(f'{D}/rows.tmp.npz', **{f'{R}_{C}': np.packbits(np.array(v, dtype=np.uint8), axis=1) for (R, C), v in by.items()})
        os.replace(f'{D}/rows.tmp.npz', f'{D}/rows.npz')
    for f in ([f'{D}/rows.npz'] if os.path.exists(f'{D}/rows.npz') else []) + sys.argv[4:]:
        L = np.load(f)
        for g in L.files:
            R, C = map(int, g.split('_'))
            X = np.unpackbits(L[g], axis=1, count=R * C).reshape(-1, R, C).astype(np.int8)
            for i in range(0, len(X), 500):
                add(X[i:i + 500])
    say(f"family '{E.get('TIE', '')}': {len(np.unique(cls))} classes; {len(cs)} patterns to begin with")
    top = int(E.get('LARGEST', '28'))
    sizes = sorted((R * C, R, C, s) for R in range(3, 11) for C in range(3, 11) for s in range(C // 2 + 1) if R * C <= top and (s or R <= C))
    stages = [[q[1:] for q in sizes if a <= q[0] <= b] for a, b in ((9, 16), (17, 21), (22, 24), (25, 26), (27, 28), (29, 30))]
    big = [tuple(map(int, a.split('x'))) for a in E.get('BIG', '10x10,12x12,9x9,14x14,9x12,11x11,16x16,10x14,9x10,12x16,13x13,20x20').split(',')]
    turn = quiet = 0
    for k in range(int(sys.argv[3])):
        if cs:
            A = sp.vstack(M).tocsr()
            v, t, w, far = TR.solve(np.array(cs), A, start, float(E.get('BOX', '3')))
            t = t[cls]
            say(f'round {k}: {len(cs)} patterns on {len(np.unique(A.indices))} classes, v = {v:.7f}, the tie moved by at most {far:.3f}')
            keep()
            if v > 1e-6:
                on = np.flatnonzero(w > 1e-10)
                bal = float(np.abs(A.T @ w).sum())
                json.dump(dict(tie=E.get('TIE', ''), v=v, balance=bal, w=[float(x) for x in w[on]], x=[[''.join(map(str, r)) for r in pats[i]] for i in on]), open(f'{D}/refuted.json', 'w'), indent=1)
                return say(f'{"REFUTED (floating point)" if bal < 1e-9 else "no tie within BOX"}: {len(on)} patterns, |sum w d| {bal:.1e}')
        else:
            t = start[cls]
        t.tofile(f'{D}/theta')
        found = 0
        for q, st in enumerate(stages):
            worst = 0.0
            for R, C, s in st:
                o = subprocess.run([f'{ROOT}/bin/tie_all', f'{D}/theta', str(R), str(C), str(s), E.get('KEEP', '200'), f'{D}/small.txt'], capture_output=True, text=True, check=True).stdout.split()
                worst = max(worst, float(o[0]) / (R * C))
                X = [plain(R, C, s, [int(x) >> i & 1 for i in range(R * C)]) for x in open(f'{D}/small.txt')]
                if X:
                    found += add(np.array(X))
            if found:
                say(f'  tori of stage {q} ({len(st)}): largest mean {worst:.6f}, {found} new')
                break
        if found:
            continue
        if E.get('ONLY_SMALL'):
            return say('SURVIVES every configuration on the small tori')
        say('  no configuration on any of the small tori beats this tie')
        while quiet < int(E.get('QUIET', '12')) and not found:
            R, C = big[turn % len(big)]
            f = f'{D}/found.bin'
            if os.path.exists(f):
                os.remove(f)
            with open(E['GPU_LOCK'], 'a') as lk:
                fcntl.flock(lk, fcntl.LOCK_EX)
                o = subprocess.run([f'{ROOT}/bin/tie_anneal_gpu', f'{D}/theta', str(R), str(C), E.get('SWEEPS', '3000'), '0.4', '0.03', '8192', '1', str(1000 + turn), f, '2', '2e-3'], capture_output=True, text=True, check=True).stdout.strip()
            if os.path.exists(f):
                a = np.fromfile(f, dtype=np.uint64).reshape(-1, R)[:400]
                found = add(TR.orbits(((a[:, :, None] >> np.arange(C, dtype=np.uint64)) & np.uint64(1)).astype(np.int8), 6))
            say(f'  {o}; {found} new')
            turn, quiet = turn + 1, 0 if found else quiet + 1
        if not found:
            return say('SURVIVES')


if __name__ == '__main__':
    main()

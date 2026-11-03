"""Close the allowed set (3x3, or 3x4) under the kappa* minimizers.

kappa* (p2_kappa_glue.py) is meaningful only if the allowed set contains every window of every
density-1/2 orbit: a missing genuine window lets a density-1/2 history count as glue (kappa* = 0
on the w = 5 cylinder before its windows were added).  Iterate: compute the kappa* minimizers of
the families and cylinders; look for a density-1/2 orbit containing each of their glue windows on
the twisted tori with NMIN..NMAX cells (33..52 by default) (p2_glue_torus.py with DMAX = 0, smallest tori first, a
window is dropped once found); add every window of every orbit found, closed under the 8 grid
symmetries and the phase swap; stop when no minimizer window is genuine.  The extra allowed
windows are saved to logs/p2_extra_allowed_33.npy (codes, for EXTRA= in p2_genuine_only.py).
For COLS ROWS = 3 4 the minimizers are those of the cylinders w = 4, 5, 6 in both orientations
(cylinder_minimizer_glue; the family graphs are too short for a 4-cell window), and the extra
windows go to logs/p2_extra_allowed_34.npy.
SEED=file.npy starts from the extra windows of an earlier run, OUT=file.npy saves elsewhere;
FAMILIES= as in p2_kappa_glue.py.
usage: [JOBS=10] [NMIN=33] [SEED=..] [OUT=..] [FAMILIES=..] python3 p2_genuine_closure.py [COLS ROWS] [NMAX]      (default 3 3 52; run from search/)"""
import os
import sys
import time
_a = [int(v) for v in sys.argv[1:]]
COLS, ROWS = _a[:2] if len(_a) >= 2 else (3, 3)
NMAX = _a[-1] if len(_a) in (1, 3) else 52
os.environ['DMAX'] = '0'
sys.argv = ['p2_glue_torus.py', str(COLS), str(ROWS), str(NMAX)]
import numpy as np
from multiprocessing import Pool
import p2_glue_torus as T
import p2_glue_family as pf
from p2_kappa_glue import minimizer_glue, cylinder_minimizer_glue

NMIN = int(os.environ.get('NMIN', '33'))   # tori <= 32: all density-1/2 orbits already in the set


def run(arg):
    N, d, mods = T.torus(arg, models=True)
    return arg[0], d, mods


def orbit_windows(W, lat, mod):
    """All pair-window codes of the orbit, both phase orders, closed under the 16 symmetries (the
    window read at the transformed offsets, so that non-square windows work too)."""
    a, b, s = lat
    def X(t, i, j):
        q, r = divmod(j, b)
        return int(mod[t % 2][r][(i - q * s) % a])
    syms = [lambda i, j, t, sx=sx, sy=sy, tr=tr, e=e: ((j if tr else i) * sx, (i if tr else j) * sy, (t + e) % 2)
            for sx in (1, -1) for sy in (1, -1) for tr in (0, 1) for e in (0, 1)]
    codes = set()
    for f in syms:
        Wf = [f(*q) for q in W]
        for j in range(b):
            for i in range(a):
                for tau in (0, 1):
                    codes.add(sum(X(tau + t, i + wi, j + wj) << n for n, (wi, wj, t) in enumerate(Wf)))
    return codes


def main():
    t0 = time.time()
    W, ok, adm = pf.allowed_table((2, 3, 4, 5, 6), COLS, ROWS)
    square = COLS == ROWS == 3
    base = int(ok.sum())
    extra = set(np.load(os.environ['SEED']).tolist()) if os.environ.get('SEED') else set()
    for it in range(1, 11):
        okx = ok.copy()
        okx[list(extra)] = True
        print(f"iteration {it}: {int(okx.sum())} allowed windows ({base} + {len(extra)}) ({time.time() - t0:.0f}s)",
              flush=True)
        res = minimizer_glue(W, okx, adm) if square else cylinder_minimizer_glue(W, okx)
        left = sorted(set().union(*[set(got) for *_, got in res.values()]))
        print(f"  {len(left)} distinct glue windows in the minimizers", flush=True)
        found, orbits = set(), []
        with Pool(int(os.environ.get('JOBS', '10'))) as pool:
            for n in range(NMIN, NMAX + 1):
                if not left:
                    break
                lat = [(a, n // a, s) for a in range(1, n + 1) if n % a == 0 for s in range(a)]
                P = np.array(left, dtype=np.int64)
                hit = np.zeros(len(P), bool)
                for L, d, mods in pool.imap_unordered(run, [(L, P) for L in lat]):
                    new = (d == 0) & ~hit
                    for k in np.flatnonzero(new):
                        orbits.append((L, mods[k]))
                        extra |= orbit_windows(W, L, mods[k]) - set(np.flatnonzero(ok).tolist())
                    hit |= d == 0
                if hit.any():
                    print(f"    N={n}: {int(hit.sum())} of them in density-1/2 orbits; extra allowed windows "
                          f"{len(extra)} ({time.time() - t0:.0f}s)", flush=True)
                found |= set(P[hit].tolist())
                left = [q for q in left if q not in found]
        print(f"  genuine after all: {len(found)}; extra allowed windows now {len(extra)} "
              f"({time.time() - t0:.0f}s)", flush=True)
        np.save(os.environ.get('OUT', f'logs/p2_extra_allowed_{COLS}{ROWS}.npy'), np.array(sorted(extra), dtype=np.int64))
        if not found:
            print(f"fixed point: no minimizer glue window occurs in a density-1/2 orbit on tori with "
                  f"{NMIN}..{NMAX} cells", flush=True)
            break


if __name__ == '__main__':
    main()

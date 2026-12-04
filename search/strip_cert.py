"""Regular strip certificates: experiments for ROADMAP Programme I (2026-12-03).

  local NAME SYMS M...      m-local skeletons (OS prop:local): reproduce the window staircase
  cegar NAME SYMS L ITERS PER
                            refinement loop (OS prop:cegar): each iteration adds the PER row-pair
                            sequences (tops and bottoms of the skeleton fake's bands) whose factor
                            automaton (suffix match, length <= L) best separates tops from bottoms
  size NAME M               bulk certificates with capped potential oscillation beta (OS prop:size)

NAME is 'full' (all admissible windows) or an allowed set (A3); SYMS is '-' or a comma list of
rot, flip, swap (coupling; sound for density, see gol_density.strips.solve).  Values are floating
LP optima; eta bounds density by 1/2 + eta/2 once verified exactly.
usage (from the repository root): python3 search/strip_cert.py local A3 rot,flip,swap 0 2 3 4"""
import os
import sys
import time
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402


def syms(arg):
    return S.symmetry_tables(arg.split(',')) if arg != '-' else []


def local(name, sy, ms):
    W, T = S.window_set(name), syms(sy)
    for m in ms:
        t = time.time()
        sk = S.local_skeleton(m)
        P = S.build_product(W, sk)
        c = S.solve(W, sk, product=P, couple=T, method='highs-ipm')
        print(f'{name} couple={sy} local m={m}: verts={P.nverts} edges={len(P.edges)} eta={c.eta:.6f} '
              f'(~{Fraction(c.eta).limit_denominator(3000)}) density<={0.5 + c.eta / 2:.6f} C={c.C:.3f} '
              f'{time.time() - t:.0f}s', flush=True)


def cegar(name, sy, L, iters, per):
    W, T = S.window_set(name), syms(sy)
    chosen = []
    sk = S.trivial_skeleton()
    for it in range(iters):
        t = time.time()
        P = S.build_product(W, sk)
        c = S.solve(W, sk, product=P, couple=T, method='highs-ipm')
        bands = S.fake_cycles(c)
        ev = S.verify_exact(c, T)
        print(f'iter {it}: K={sk.K} verts={P.nverts} edges={len(P.edges)} eta={c.eta:.6f} '
              f'(~{Fraction(c.eta).limit_denominator(5000)}) density<={0.5 + c.eta / 2:.6f} '
              f'verified density<={float(Fraction(1, 2) + ev / 2):.7f} bands={len(bands)} {time.time() - t:.0f}s', flush=True)
        for w, letters, mc in bands[:6]:
            pic = S.band_picture(letters)
            print(f'   band p={len(letters)} w={w:.4f} chi={mc:+.3f}  {pic[0]} / {pic[1]} / {pic[2]}', flush=True)
        if c.eta < 1e-9:
            break
        cands = []
        for w, letters, mc in bands:
            if len(letters) > 3 * L:
                continue
            for sq in ([S.top(d) for d in letters], [S.bot(d) for d in letters]):
                if sq not in chosen and sq not in cands:
                    cands.append(sq)
        scored = sorted(((S.discrepancy(S.factor_skeleton(chosen + [sq], L), bands), sq) for sq in cands),
                        key=lambda x: -x[0])
        print(f'   best new discrepancies: {[round(s, 4) for s, _ in scored[:per]]}', flush=True)
        chosen += [sq for s, sq in scored[:per]]
        sk = S.factor_skeleton(chosen, L)


def size(name, m):
    W = S.window_set(name)
    sk = S.local_skeleton(m)
    P = S.build_product(W, sk)
    for beta in [None, 2.0, 1.0, 0.75, 0.5, 0.25]:
        eta, osc = S.solve_bulk(W, sk, beta, product=P)
        print(f'{name} m={m} beta cap {beta}: eta={eta:.6f} osc={osc:.4f} (eta + osc = {eta + osc:.4f})', flush=True)


if __name__ == '__main__':
    cmd, a = sys.argv[1], sys.argv[2:]
    if cmd == 'local':
        local(a[0], a[1], [int(x) for x in a[2:]])
    elif cmd == 'cegar':
        cegar(a[0], a[1], int(a[2]), int(a[3]), int(a[4]))
    elif cmd == 'size':
        size(a[0], int(a[1]))

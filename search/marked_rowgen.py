"""The marked programme solved on its nearly tight rows, for the growth loop (2026-12-28, ROADMAP P.6): the rows stay in main memory (search/marked_work.py), the card holds only the working set.

A round of the loop starts from the point of a coarser table, close to a solution.  The LP is solved on the rows with slack < THETA for STEPS[0] iterations, then every row is looked at, the rows
with slack < THETA / 2 join (those that were in stay), and so on: strip_fast_lp.solve_rows, which closed period 2 that way (11 % of the rows, a third of the time an iteration), for graphs of which
not even the bare rows fit on the card.  h outside the working set is settled before every look (marked_work.Full.settle), so only rows on cycles can be violated for long.

No bound on the moves of phi, u and Theta (marked_work's MOVE): there the next set replaced the last one; here it contains it.  What to watch is "largest violation" on all rows, from look to look.
The dual value is one of the whole LP (multiplier 0 on the rows left out).  The primal eta is that of the working set; the last line says how far all rows are violated.

usage: marked_rowgen.py GRAPH SAVE.npz        the arguments, WARM=, WARM_GRAPH= and the file written are those of search/marked_lp.py
env THETA=0.04, STEPS='1000 2000 5000' (iterations between the looks), CARD (bytes for the LP; 14.3e9, or what the card has), MAXROWS=4.5e8, TOL, DROP=0.05, SWEEPS=40, OMEGA_MIN, LOG_EVERY, LOOKS=2 (more looks of a fourth of the last step while a row is violated by more than BAD=0.02)"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG            # noqa: E402
import marked_lp as ML               # noqa: E402
import marked_work as MW             # noqa: E402

E, say = os.environ, MW.say


def lift(F, T, point, graph, steps=8):
    """marked_lp.lift without an operator: a solved point of a coarser table (T['old']), or of the same graph, as a marked_work.Point on the graph F"""
    Z, od, pt = np.load(point), MG.load(graph), MW.Point(F.nv, F.K)
    assert 'wide' not in Z.files, 'a tie on wider blocks has no place here'
    same = len(od['key']) == F.nv and np.array_equal(od['key'], F.key)
    old = np.arange(F.K) if same else T['old'].astype(np.int64)
    im, up, fl = ML.old_vertices(od['key'], F.key, old)
    h, cos = Z['h'], Z['cosets']
    pt.eta, pt.omega = float(Z['eta']), float(Z['omega'])
    pt.h = np.where(im >= 0, h[im], h.min())
    pt.phi = Z['phi'][old].ravel().astype(np.float64)
    pt.u[cos] = pt.u[ML.images(cos)[1]] = Z['u']             # the same on a block and its flip
    pt.theta[Z['pairs']] = Z['theta']
    pt.e, m = ML.lift_mu(F.deg, F.first, F.c.numpy(), F.dst.numpy(), im, up, fl, od, Z['mu'], steps)
    pt.mu = m.astype(np.float32)
    k = pt.mu > 0
    pt.e, pt.mu = pt.e[k], pt.mu[k]
    pt.core[:] = True                                        # the first look takes h as it is
    say(f'start: eta {pt.eta:.7f}, {len(pt.e)} rows with a multiplier, mass {pt.mu.sum():.6f}')
    return pt


def solve(F, T, pt, theta, steps, card, maxrows, tol, drop=0.05, sweeps=40, looks=2, bad=0.02):
    """the stretches; returns the last result of marked_work.round_ and the largest violation on all rows after it"""
    cuts, r, i, top = None, None, 0, None
    while True:
        last = i >= len(steps)
        if last:                                             # look at what came out
            h, P, G = F.dense(pt)
            n = F.settle(pt, h, P, G, drop, sweeps)
            pt.h = h.cpu().numpy()
            top, cnt, *_ = F.near(h, P, G, 1e-9, 0)
            del h, P, G
            F.detach()
            say(f'  LOOK: largest violation {top:.2e} on all rows (rest settled in {n[0]} sweeps, last rise {n[1]:.1e}); rows with slack below ' + ', '.join(f'{c:g}: {x}' for c, x in zip(F.CUTS, cnt)))
            if top <= bad or i >= len(steps) + looks:
                return r, top
        it = steps[min(i, len(steps) - 1)] // (4 if last else 1)
        top, r = MW.round_(F, T, pt, it, theta if i == 0 else theta / 2, card, maxrows, 0.0 if last else drop, 1 if last else sweeps, tol, 0, cuts=cuts, keep=True)
        cuts, r.rows = r.rows, None
        F.torch.cuda.empty_cache()
        i += 1


def save(F, T, pt, r, path):
    """as marked_lp.MarkedOp.save: what the loop reads"""
    pre = np.unique(F.blk & 0x3FFFFFFF).astype(np.int64)
    code = np.unique(ML.images((pre[:, None] << 3 | np.arange(8)).ravel()))
    cos = code[ML.images(code)[1] >= code]                   # one of a block and its flip
    x, y, m = ML.planes(code)
    pairs = np.unique(np.concatenate([ML.pair_class(x, y), ML.pair_class(y, x ^ m)]))
    mu = np.zeros(F.N, dtype=np.float32)
    mu[pt.e] = pt.mu
    np.savez(path + '.tmp.npz', eta=pt.eta, dual=r.dual_obj, kkt=r.kkt, omega=pt.omega, iterations=pt.it, h=pt.h, key=F.key, phi=pt.phi.reshape(-1, 64), u=pt.u[cos], cosets=cos, theta=pt.theta[pairs], pairs=pairs, mu=mu)
    os.replace(path + '.tmp.npz', path)


def main():
    graph, out = sys.argv[1:3]
    T, F = ML.load_table(graph), MW.Full(graph)
    pt = lift(F, T, E['WARM'], E['WARM_GRAPH'])
    size = F.torch.cuda.get_device_properties(F.dev).total_memory
    r, top = solve(F, T, pt, float(E.get('THETA', '0.04')), [int(float(x)) for x in E.get('STEPS', '1000 2000 5000').split()], float(E.get('CARD', 0.86 * size)), int(float(E.get('MAXROWS', '4.5e8'))),
                   float(E.get('TOL', '1e-5')), float(E.get('DROP', '0.05')), int(E.get('SWEEPS', '40')), int(E.get('LOOKS', '2')), float(E.get('BAD', '0.02')))
    save(F, T, pt, r, out)
    say(f'eta = {pt.eta:.7f} (dual {r.dual_obj:.7f}, kkt {r.kkt:.1e}, {pt.it} iterations); worst violation {top:.1e} on all rows; F(F(x)) != x at {marked_share(F, pt):.5f} of the cells')


def marked_share(F, pt):
    """the share of the multipliers' mass on blocks whose middle cell has a mark (marked_lp prints the same)"""
    v = np.searchsorted(F.first, pt.e, side='right') - 1
    c, b, key = F.c.numpy()[pt.e], F.blk[v], F.key[v]
    silent = ((b >> 30 & c >> 6 | b >> 31 & c >> 7) & 1) > 0
    own = F.own.cpu().numpy()[((key >> np.uint64(50)).astype(np.int64) & 0x3FFF) << 6 | (c & 63)] > 0
    m = pt.mu.astype(np.float64) * ~silent
    return float(m[own].sum() / m.sum())


if __name__ == '__main__':
    main()

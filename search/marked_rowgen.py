"""The marked programme solved on its nearly tight rows, for the growth loop (2026-12-28, ROADMAP P.6): the rows stay in main memory (search/marked_work.py), the card holds only the working set.

A round of the loop starts from the point of a coarser table, close to a solution.  The LP is solved on the rows with slack < THETA for STEPS[0] iterations, then every row is looked at, the rows
with slack < THETA / 2 join (those that were in stay), and so on: strip_fast_lp.solve_rows, which closed period 2 that way (11 % of the rows, a third of the time an iteration), for graphs of which
not even the bare rows fit on the card.  h outside the working set is settled before every look (marked_work.Full.settle), so only rows on cycles can be violated for long.

No bound on the moves of phi, u and Theta (marked_work's MOVE) from a good start: there the next set replaced the last one; here it contains it.  What to watch is "largest violation" on all rows, from look to look.
The dual value is one of the whole LP (multiplier 0 on the rows left out).  The primal eta is that of the working set; the last line says how far all rows are violated.

usage: marked_rowgen.py GRAPH SAVE.npz|-        the arguments, WARM=, WARM_GRAPH= and the file written are those of search/marked_lp.py
A solve that starts from a point of the same table with a value below NEAR0=3e-4 takes MOVES_ON='0.005 0.003 0.002 0.001' for MOVES and OMEGA_MAX=1e-5 (MOVES_ON='as before': no change).
A solve that ends near 0 (both values within NEAR_TAIL=5e-4) without having settled goes on by itself with these moves for STEPS_TAIL='4000 5000 5000' (TAIL=0: not).
env DETOUR=1 (rows are chosen by the slack of the cheapest way from the rows with a multiplier through the row and back, marked_work.Full.detours: at 5.5 % of the rows of a closed table on the card the solve stays near, by their own slack it runs away; THETA then bounds that, 0.3; worse than slack on 4.9e9 rows, ROADMAP G.14), TIGHT=0.5 (with it: share of the card for nearly tight cycles),
THETA=0.04, STEPS='1000 2000 5000' (iterations between the looks), CARD (bytes for the LP; 78 % of the card: the estimate is up to 2 GB too low on 4.47e9 rows), MAXROWS=4.5e8, TOL, DROP=0.05, SWEEPS=40, MOVES='0' ('auto 0.03': class Trust; phi, u and Theta move by at most that much in the stretches, 0: no bound, the last one from then on; for a start with violations above 0.1, from which the solve
without a bound ran away: 2.0, 579, 3 300 in two looks), OMEGA_MIN, OMEGA_MAX (in stretches whose moves are at most SMALL=0.005: the step weight climbs otherwise, strip_fast_lp.solve), LOG_EVERY, BOTH=0 (at most that many sweeps of a look move h on all vertices, fewer if the largest rise has not halved in STALL=4 of them, and the slack limit is raised by what the worst violated cycle gains a step; 30 for a bad start), LOOKS=2 (more looks of a fourth of the last step while a row is violated by more than BAD=0.02), STATE=file (the point after every stretch, and where to go on from; '-' as SAVE writes nothing else), FIX_ETA=v (as in marked_lp.py: a point that satisfies every row at eta = v)"""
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
    Z, od, pt = np.load(point), MG.view(graph), MW.Point(F.nv, F.K)
    assert 'wide' not in Z.files or MW.FOUR and int(Z['wide_n']) < 0, 'the point has a tie that this run does not'
    if 'wide' in Z.files:
        ids = ML.FourTies.columns(MW.FOUR)[2]
        at = np.minimum(np.searchsorted(Z['wide_id'], ids), len(Z['wide_id']) - 1)
        pt.wide = np.where(Z['wide_id'][at] == ids, Z['wide'][at], 0.0)
    same = len(od['key']) == F.nv and np.array_equal(od['key'], F.key)
    old = np.arange(F.K) if same else T['old'].astype(np.int64)
    im, up = np.empty(F.nv, dtype=np.int64), np.empty(F.nv, dtype=bool)
    for a in range(0, F.nv, 1 << 24):                        # by pieces: the closed table has 209 M vertices
        im[a:a + (1 << 24)], up[a:a + (1 << 24)], fl = ML.old_vertices(od['key'], F.key[a:a + (1 << 24)], old)
    if (im < 0).any():                                       # T['old'] may be a map that does not refine (search/marked_represent.py): h of these vertices comes from the first settling
        say(f'  {int((im < 0).sum())} of {F.nv} vertices over none of the other graph')
    h, cos = Z['h'], Z['cosets']
    pt.eta, pt.omega = float(Z['eta']), float(Z['omega'])
    pt.h = np.where(im >= 0, h[im], h.min())
    phi, m = Z['phi'][old].astype(np.float64), MG.flip_map(T['tab'])
    m = np.where(m >= 0, m, np.arange(F.K))
    pt.phi = ((phi - phi[m][:, MG.FLIP64]) / 2).ravel()      # odd under the flip, whatever the map is
    pt.u[cos] = pt.u[ML.images(cos)[1]] = Z['u']             # the same on a block and its flip
    pt.theta[Z['pairs']] = Z['theta']
    pt.e, m = ML.lift_mu(F.deg, F.first, F.c.numpy(), F.targets(), im, up, fl, od, MG.multipliers(Z), steps)
    pt.mu = m.astype(np.float32)
    k = pt.mu > 0
    pt.e, pt.mu = pt.e[k], pt.mu[k]
    pt.core[:] = im >= 0                                     # the first look takes h as it is
    say(f'start: eta {pt.eta:.7f}, {len(pt.e)} rows with a multiplier, mass {pt.mu.sum():.6f}')
    return pt


class Trust:
    """MOVES='auto 0.03': how far phi, u and Theta may move in a stretch, by the largest violation on all rows that the stretch before left: over `high` 0.4 of the last bound, under `low` twice as far.
    Bounds that only shrink make the rows left out hold (70 074 windows with 5.5 % of the rows on the card: worst row 0.1 to 0.001) but may stop above the value (0.0002 there, true value 0, 2026-12-30)"""

    def __init__(self, first, high=0.02, low=0.003, least=1e-4):
        self.now, self.most, self.high, self.low, self.least, self.seen = first, first, high, low, least, False

    def __call__(self, top):
        if self.seen:                                        # the first look shows what the lift left, not a step
            self.now = max(self.least, 0.4 * self.now) if top > self.high else min(self.most, 2 * self.now) if top < self.low else self.now
        self.seen = True
        say(f'  phi, u and Theta move by at most {self.now:.2g}')
        return self.now


def moves_of(s):
    w = s.split()
    return [Trust(*(float(x) for x in w[1:]))] if w and w[0] == 'auto' else [float(x) for x in w]


def solve(F, T, pt, theta, steps, card, maxrows, tol, drop=0.05, sweeps=40, looks=2, bad=0.02, fix=None, moves=(0,)):
    """the stretches; fix: eta is held there (above the value), no minimum, only a point that satisfies every row; returns the last result of marked_work.round_ and the largest violation on all rows after it"""
    r, i, top = None, 0, None
    F.detour = bool(E.get('DETOUR')) and fix is None         # a point at a fixed eta has no multipliers to measure from
    F.tight = float(E.get('TIGHT', '0.5')) if F.detour else 0.0
    if F.also is None:
        F.also = F.torch.zeros(F.N, dtype=F.torch.uint8)
        F.also[F.torch.as_tensor(pt.e)] = 2
    if fix is not None:                                      # the multipliers of the minimum are of no use
        pt.eta, pt.omega, pt.e, pt.mu = fix, 1e-3, pt.e[:0], pt.mu[:0]
    while True:
        last = i >= len(steps)
        if last or (fix is not None and i):                  # look at what came out; at a fixed eta the end is a point that satisfies every row, however few stretches it took
            kept, lists = F.also, MW.short(F)                # short() is asked before the marks are put away
            if lists and not F.slim():
                F.also = None
                try:
                    h, P, G = F.dense(pt)
                    *n, _, top, cnt = F.settled(h, P, G, ~F.torch.as_tensor(pt.core, device=F.dev), drop, sweeps)
                    n, pt.h = (n[0], n[2]), h.cpu().numpy()
                except MemoryError as x:
                    say(f'  {x}: passes over all rows')
                    F.cramped = True
                h = P = G = None
            if lists and F.slim():
                F.detach()
                F.torch.cuda.empty_cache()
                pt.h, *n, _, top, cnt = F.slim_settled(pt, ~pt.core, drop, sweeps)
            elif not lists:
                h, P, G = F.dense(pt)
                n = F.settle(pt, h, P, G, drop, sweeps)
                pt.h, F.also = h.cpu().numpy(), None
                top, cnt, *_ = F.near(h, P, G, 1e-9, 0)
                h = P = G = None
            F.also = kept
            del kept
            F.detach()
            say(f'  LOOK: largest violation {top:.2e} on all rows (rest settled in {n[0]} sweeps, last rise {n[1]:.1e}); rows with slack below ' + ', '.join(f'{c:g}: {x}' for c, x in zip(F.CUTS, cnt)))
            if top <= (bad if last else 1e-7) or i >= len(steps) + looks:
                F.also = None
                return r, top
        it = steps[min(i, len(steps) - 1)] // (4 if last else 1)
        top, r = MW.round_(F, T, pt, it, theta if i == 0 or F.detour else theta / 2, card, maxrows, 0.0 if last else drop, 1 if last else sweeps, tol, moves[min(i, len(moves) - 1)], keep=True, fix=fix is not None)
        if MW.short(F):                                      # which of them stay is decided by their slack (marked_work.Short)
            F.also.clamp_(max=1)
            F.also[F.torch.as_tensor(r.rows)] = 1
        else:
            if F.detour or np.count_nonzero(F.also.numpy()) + len(r.rows) > min(0.4 * card / 14, 0.8 * maxrows):      # the rows that were in before stay in, as long as they leave room for others (torch's sum makes 8 bytes of a mark: 60 GB, 2026-12-30)
                F.also[:] = 0
            if not F.detour:
                F.also[F.torch.as_tensor(r.rows)] = 1
        F.also[F.torch.as_tensor(pt.e)] = 2
        r.rows = None
        F.torch.cuda.empty_cache()
        if E.get('STATE'):
            pt.save(E['STATE'], look=i, also=np.packbits(F.also.numpy()), tail=bool(E.get('IN_TAIL')))
        i += 1


def save(F, T, pt, r, path, worst=np.nan):
    """as marked_lp.MarkedOp.save: what the loop reads; worst: the largest violation on all rows"""
    pre = np.unique(F.blk & 0x3FFFFFFF).astype(np.int64)
    code = np.unique(ML.images((pre[:, None] << 3 | np.arange(8)).ravel()))
    cos = code[ML.images(code)[1] >= code]                   # one of a block and its flip
    x, y, m = ML.planes(code)
    pairs = np.unique(np.concatenate([ML.pair_class(x, y), ML.pair_class(y, x ^ m)]))
    np.savez(path + '.tmp.npz', eta=pt.eta, dual=r.dual_obj, kkt=r.kkt, omega=pt.omega, iterations=pt.it, h=pt.h, key=F.key, phi=pt.phi.reshape(-1, 64), u=pt.u[cos], cosets=cos, theta=pt.theta[pairs], pairs=pairs, mu_at=pt.e, mu_val=pt.mu, worst=worst,
             **(dict(wide=pt.wide, wide_id=ML.FourTies.columns(MW.FOUR)[2], wide_n=MW.FOUR) if MW.FOUR else {}))
    os.replace(path + '.tmp.npz', path)


def near_zero(graph, eta):
    """a solve that goes on from a point of this very table with a value near 0 (also one that was cut off): moves of 0.03 undo what has settled (unit 302, 2026-12-30: 23 rows violated by 0.01, then
    363; with small moves and a ceiling for the step weight none)"""
    on, near = E.get('MOVES_ON', '0.005 0.003 0.002 0.001'), float(E.get('NEAR0', '3e-4'))
    if on == 'as before' or E.get('FIX_ETA') or E.get('WARM_GRAPH') != graph or eta >= near or float(np.load(E['WARM'])['dual']) >= near:
        return False
    E['MOVES'] = on
    E.setdefault('OMEGA_MAX', '1e-5')
    return True


def wants_tail(eta, dual, kkt, top):
    """the value looks like 0 and the solve has not settled (marked_loop.closed): go on with small moves.  Both numbers near 0 from either side; a solve that is far off is far off on some row or number"""
    return max(abs(eta), abs(dual)) < float(E.get('NEAR_TAIL', '5e-4')) and (kkt > float(E.get('KKT_STOP', '5e-5')) or top > float(E.get('WORST_STOP', '1e-3')))


def main():
    graph, out = sys.argv[1:3]
    T, F = ML.load_table(graph), MW.Full(graph)
    tail = False
    if E.get('STATE') and os.path.exists(E['STATE']):
        pt, Z = MW.Point.load(E['STATE']), np.load(E['STATE'])
        if 'also' in Z.files:                                # the rows that were in the working set stay in
            F.also = F.torch.as_tensor(np.unpackbits(Z['also'], count=F.N))
            F.also[F.torch.as_tensor(pt.e)] = 2
        tail = 'tail' in Z.files and bool(Z['tail'])         # it was cut off in the stretches with small moves
        say(f'going on after {pt.it} iterations, eta {pt.eta:.7f}')
    else:
        pt = lift(F, T, E['WARM'], E['WARM_GRAPH'])
        if E.get('STATE'):
            pt.save(E['STATE'])
    if on := near_zero(graph, pt.eta):
        say(f'  solving on near 0: moves {E["MOVES"]}, step weight at most {E["OMEGA_MAX"]}')
    size, fix = F.torch.cuda.get_device_properties(F.dev).total_memory, float(E['FIX_ETA']) if E.get('FIX_ETA') else None

    def go(steps, moves):
        return solve(F, T, pt, float(E.get('THETA', '0.04')), [int(float(x)) for x in steps.split()], float(E.get('CARD', 0.78 * size)), int(float(E.get('MAXROWS', '4.5e8'))), float(E.get('TOL', '1e-5')),
                     float(E.get('DROP', '0.05')), int(E.get('SWEEPS', '40')), int(E.get('LOOKS', '2')), float(E.get('BAD', '0.02')), fix, moves_of(moves))
    if not tail:
        r, top = go(E.get('STEPS', '1000 2000 5000'), E.get('MOVES', '0'))
        tail = fix is None and not on and E.get('TAIL', '1') != '0' and wants_tail(pt.eta, r.dual_obj, r.kkt, top)
    if tail:                                                 # the loop of a unit takes this without being told: large moves end at 0.0003 and never settle on tables that do not fit on the card
        E['IN_TAIL'] = '1'
        E.setdefault('OMEGA_MAX', '1e-5')
        steps, moves = E.get('STEPS_TAIL', '4000 5000 5000'), E.get('MOVES_ON', '0.005 0.003 0.002 0.001')
        say(f'  near 0 and not settled: on with moves {moves}, step weight at most {E["OMEGA_MAX"]}')
        r, top = go(steps, moves)
    if out != '-':
        save(F, T, pt, r, out, top)
    say(f'eta = {pt.eta:.7f} (dual {r.dual_obj:.7f}, kkt {r.kkt:.1e}, {pt.it} iterations); worst violation {top:.1e} on all rows; F(F(x)) != x at {marked_share(F, pt):.5f} of the cells')


def marked_share(F, pt):
    """the share of the multipliers' mass on blocks whose middle cell has a mark (marked_lp prints the same)"""
    v = np.searchsorted(F.first, pt.e, side='right') - 1
    c, b, key = F.c.numpy()[pt.e], F.blk[v], F.key[v]
    silent = ((b >> 30 & c >> 6 | b >> 31 & c >> 7) & 1) > 0
    own = F.own.cpu().numpy()[((key >> np.uint64(50)).astype(np.int64) & 0x3FFF) << 6 | (c & 63)] > 0
    m = pt.mu.astype(np.float64) * ~silent
    return float(m[own].sum() / max(m.sum(), 1e-300))


if __name__ == '__main__':
    main()

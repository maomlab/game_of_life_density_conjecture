"""The marked programme on all windows by stages of windows on one small card (2026-12-27, ROADMAP P.2), with search/marked_work.py.

A stage is a set of windows; its rows, pruned, are a graph of their own in main memory.  Of a point only phi, f and Theta count: its VALUE is the least eta for which some h makes every row
of the stage hold (marked_work.relax: h by value iteration, on all rows).  A round solves the LP on the nearly tight rows with phi, f, Theta in a box around the point.  The new point is
taken only if its value is less.  Otherwise the box gets smaller, and the nearly tight rows of the point that failed stay in the working set.  So the value never rises within a stage.
(The first version took every step and looked at the eta of the small programme: after 16 000 iterations of stage 2 that was 0.0027, and the value was 0.031.)

The value is also what the point proves in floating point: density <= 1/2 + value / 2 for oscillators with these windows.

usage: marked_stages.py whole GRAPH STATE.npz [POINT.npz SMALLER_GRAPH OVER.npz]        no stages: all rows of GRAPH, from a point of search/marked_lp.py over a smaller table of the sea
usage: marked_stages.py GRAPH STAGES.npz STATE.npz [first point: STATE:GRAPH of marked_work.py]        STAGES.npz: W0, W1, ... masks of windows by x | y << 9, each in the next
env ROUNDS=12 ITERS=8000 RATIO=16 MOVE=0.02 GOAL=4e-3 (go to the next stage at this value) LAST=2e-4 (the goal of the last stage) LONGEST=24000 (iterations of a round) CARD=15.3e9 STOP=file"""
import gc
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_lp as ML               # noqa: E402
import marked_work as MW             # noqa: E402

say = MW.say


class Run:
    def __init__(self, F, T, state, card=15.3e9, stop=''):
        self.F, self.T, self.state, self.card, self.stop = F, T, state, card, stop
        self.S = self.st = self.pt = None

    def clean(self):
        gc.collect()
        self.F.torch.cuda.empty_cache()
        sys.stdout.flush()

    def enter(self, k, win, before, seen, pt, old, st=None):
        """the graph of stage k and the point on it; old: the graph that pt belongs to"""
        F = self.F
        F.detach()
        self.k, self.st = k, st or MW.Stage(F, win, before, seen)
        say(f'===== stage {k}: {int(win.sum())} windows, {int(self.st.alive.sum())} vertices, {int(self.st.ok.sum())} blocks, {int(self.st.new.sum())} of them new')
        S = self.st.compact(F)
        say(f'  its own graph: {S.nv} vertices, {S.N} rows')
        if self.S is not None and old is self.S:
            pt.core = np.ones(old.nv, dtype=bool)            # relax gave every vertex its h
        self.pt = (MW.shrink if len(old.key) > S.nv else MW.carry)(pt, old, S)
        self.S = S
        self.clean()

    def near_tight(self, pt, theta, cap):
        """rows that keep the value of this point from being smaller, as cuts"""
        h, P, G = self.st.dense(self.S, pt)
        _, _, e, s, d, _ = self.S.near(h, P, G, theta, cap)
        del h, P, G
        self.S.detach()
        k, nv, _ = self.S.trim(s, d)
        say(f'  cuts: {len(k)} rows with slack < {theta} on {nv} vertices')
        return e[k], s[k], d[k]

    def solve(self, pt, iters, theta, move, wide, far, cuts, settled=True):
        torch, self.st.wide, self.st.far = self.F.torch, wide, far
        for _ in range(5):
            trial = MW.Point.__new__(MW.Point)
            trial.__dict__.update({f: v.copy() if isinstance(v, np.ndarray) else v for f, v in pt.__dict__.items()})
            try:
                r = MW.round_(self.S, self.T, trial, iters, theta, self.card, int(4e8), 0.05, 40, 5e-6, move, self.st, settled, cuts)[1]
                self.clean()
                return trial, r
            except torch.OutOfMemoryError as err:
                msg = str(err)[:120]
            self.card *= 0.92
            say(f'OUT OF MEMORY ({msg}): the working set may take {self.card / 1e9:.1f} GB from now on')
            self.S.detach()
            self.clean()
        raise SystemExit('the card is too small')

    OPENING = ((6000, 0.12, 0.05, 3.0, 1.0), (5000, 0.12, 0.03, 2.0, 0.4), (5000, 0.12, 0.02, 1.0, 0.15))      # iterations, theta, move, and slack and box of what is new

    def go(self, rounds=12, iters=8000, ratio=16.0, move=0.02, goal=2e-4, longest=24000, opening=OPENING):
        """rounds of one stage.  While the new unknowns are far from their values the point's own value is large, and at it the old rows all look slack; the first step by such a set promised 0.04 and
        gave 0.84 (stage 3).  So first `opening`: the old rows at their own eta, the rows of new blocks all in the set, every step taken.  Then only steps that lower the value.
        ratio: rows with slack < value + ratio * move are in the working set.  Measured on stage 2: with 4 a step made the value worse, with 10 a tenth of the promised gain was there on all rows, with 16 two thirds."""
        S, st = self.S, self.st
        if int(st.new.sum()):
            st.enter(S, self.pt, 60)
            self.clean()
            for i, (n, theta, box, wide, far) in enumerate(opening):
                say(f'opening {i}: {n} iterations, theta {theta}, move {box}, new {wide} {far}')
                self.pt, r = self.solve(self.pt, n, theta, box, wide, far, None, i == 0)
                say(f'STAGE {self.k} opening {i}: programme eta {r.primal_obj:.6f} dual {r.dual_obj:.6f} KKT {r.kkt:.1e}; value on its rows {r.value:.6f}')
        value, _ = MW.relax(S, st, self.pt)
        self.clean()
        self.save()
        cuts = None
        for i in range(rounds):
            if value < goal or (self.stop and os.path.exists(self.stop)):
                break
            theta = min(max(ratio * move, 0.05) + value, 1.5)
            say(f'round {i}: value {value:.6f}; {iters} iterations, theta {theta:.3f}, move {move:.4f}')
            trial, r = self.solve(self.pt, iters, theta, move, 0.0, 0.0, cuts)
            new, left = MW.relax(S, st, trial)
            self.clean()
            move = min(move, r.move)                         # what the card allowed
            say(f'STAGE {self.k} round {i}: programme eta {r.primal_obj:.6f} dual {r.dual_obj:.6f} KKT {r.kkt:.1e}; value on its rows {r.value:.6f}, on all rows {new:.6f} (before {value:.6f})')
            inexact = r.value - r.primal_obj > 0.5 * (value - r.primal_obj)      # the small programme itself is not solved well enough
            if new < value:
                kept = (value - new) / max(value - r.primal_obj, 1e-9)          # how much of the promised gain is there on all rows
                move *= 1.6 if kept > 0.6 else 0.6 if kept < 0.2 and not inexact else 1.0
                self.pt, value, cuts = trial, new, None
                self.save()
            else:
                cuts = self.near_tight(trial, theta, int(5e7))
                for q in ('e', 'mu', 'omega'):
                    setattr(self.pt, q, getattr(trial, q))
                if not inexact:
                    move *= 0.5
            if inexact:
                iters = min(int(1.5 * iters), longest)
        self.pt.eta = value
        self.save()
        os.replace(self.state, f'{self.state[:-4]}_{self.k}.npz')      # the end of every stage stays: a bad start of the next one must not cost it
        os.link(f'{self.state[:-4]}_{self.k}.npz', self.state)
        return value

    def forget_new(self):
        """back to the start of the stage, as far as its state on disk allows: what is new is 0 again, and eta is the value of the old rows alone"""
        S, st, pt, t = self.S, self.st, self.pt, self.F.torch
        new = st.new.numpy()
        pt.phi[~st.old['phi']], pt.u[new], pt.theta[~st.old['theta']] = 0.0, 0.0, 0.0
        pt.eta, pt.core = 0.0, np.zeros(S.nv, dtype=bool)
        h, P, G = st.dense(S, pt)
        G[:MW.NB][st.new.to(S.dev)] = -1e6
        h[:] = 0.0
        pt.eta = 1.003 * S.gain(h, P, G) + 1e-5
        del h, P, G
        S.detach()
        say(f'  what is new in stage {self.k} is 0 again; the old rows alone have the value {pt.eta:.6f}')

    def save(self):
        S, pt = self.S, self.pt
        src = np.searchsorted(S.first, pt.e, side='right') - 1
        pt.save(self.state, stage=self.k, key=S.key, row_v=src, row_c=S.c.numpy()[pt.e], seen_phi=self.st.seen['phi'], seen_theta=self.st.seen['theta'], ok=self.st.ok.numpy(), win=self.st.win)


def main():
    graph, stages, state = sys.argv[1:4]
    E, Z = os.environ.get, np.load(stages)
    W = [Z[f'W{i}'] for i in range(len(Z.files))]
    T, F = ML.load_table(graph), MW.Full(graph)
    R = Run(F, T, state, float(E('CARD', '15.3e9')), E('STOP', ''))
    opt = dict(rounds=int(E('ROUNDS', '12')), iters=int(E('ITERS', '8000')), ratio=float(E('RATIO', '16')), move=float(E('MOVE', '0.02')), goal=float(E('GOAL', '4e-3')), longest=int(E('LONGEST', '24000')))
    if os.path.exists(state):                                # go on with the stage of the state
        k, seen, pt, S = resume(R, state)
        ok = F.torch.as_tensor(np.load(state)['ok'])
        R.enter(k, W[k], ok, seen, pt, S)
        R.go(**opt)
    else:
        k, seen = -1, dict(phi=np.zeros(64 * F.K, dtype=bool), theta=np.zeros(1 << 18, dtype=bool))
        pt, S, ok = MW.Point(F.nv, F.K), F, F.torch.zeros(MW.NB, dtype=F.torch.bool)
        if len(sys.argv) > 4:
            a, b = sys.argv[4].split(':')
            pt = MW.carried(F, a, b)
            seen['phi'], seen['theta'] = pt.phi != 0, pt.theta != 0
            ok = F.prune(F.allowed(W[0]))[0]                 # nothing is new in the first stage
            F.only(None)
    while k + 1 < len(W) and not (R.stop and os.path.exists(R.stop)):
        old, before = (R.S, R.st.ok.clone()) if R.S is not None else (S, ok)
        R.enter(k + 1, W[k + 1], before, seen, R.pt if R.pt is not None else pt, old)
        k += 1
        opt['goal'] = float(E('LAST', '2e-4')) if k == len(W) - 1 else opt['goal']
        say(f'STAGE {k} ends with value {R.go(**opt):.6f}')


class Whole(MW.Stage):
    """all rows of a graph as one stage in which nothing is new"""

    def __init__(self, F):
        t = F.torch
        self.win, self.wide, self.far = np.zeros(1, dtype=bool), 0.0, 0.0
        self.ok, self.new, self.alive = t.ones(MW.NB, dtype=t.bool), t.zeros(MW.NB, dtype=t.bool), t.ones(F.nv, dtype=t.bool)
        self.newv = t.zeros(F.nv, dtype=t.bool)
        self.seen = dict(phi=np.ones(64 * F.K, dtype=bool), theta=np.ones(1 << 18, dtype=bool))
        self.old = self.seen


def from_coarser(F, T, point, graph, over):
    """the point that search/marked_lp.py saved over a smaller table of the sea, on this graph; over: for every state of this sea its state in that one (search/strip_joint_table.py)"""
    Z, od, pt = np.load(point), {f: np.fromfile(f'{graph}.{f}', dtype=dt) for f, dt in (('key', np.uint64), ('deg', np.uint16), ('c', np.uint8), ('blk', np.uint32))}, MW.Point(F.nv, F.K)
    old = ML.state_map(T, ML.load_table(graph), over)
    im, up, fl = ML.old_vertices(od['key'], F.key, old)
    assert (im >= 0).all(), f'{int((im < 0).sum())} vertices over none of the smaller graph: do both tables reject the same words?'
    pt.eta, pt.h, pt.phi, pt.omega, pt.core = float(Z['eta']), Z['h'][im].astype(np.float64), Z['phi'][old].ravel().astype(np.float64), float(Z['omega']), np.ones(F.nv, dtype=bool)
    pt.u[Z['cosets']] = pt.u[ML.images(Z['cosets'])[1]] = Z['u']
    pt.theta[Z['pairs']] = Z['theta']
    pt.e, pt.mu = ML.lift_mu(F.deg, F.first, F.c.numpy(), F.dst.numpy(), im, up, fl, od, Z['mu'])
    say(f'lifted: eta {pt.eta:.6f}, {len(od["key"])} -> {F.nv} vertices; multipliers on {len(pt.e)} rows, mass {float(pt.mu.sum()):.5f}')
    return pt


def whole(graph, state, *first):
    """all rows of one graph from a point over a smaller table"""
    T, F, E = ML.load_table(graph), MW.Full(graph), os.environ.get
    R = Run(F, T, state, float(E('CARD', '15.3e9')), E('STOP', ''))
    R.S, R.st, R.k = F, Whole(F), 0
    R.pt = MW.Point.load(state) if os.path.exists(state) else from_coarser(F, T, first[0], first[1], np.load(first[2])['old'])
    value = R.go(rounds=int(E('ROUNDS', '40')), iters=int(E('ITERS', '6000')), ratio=float(E('RATIO', '16')), move=float(E('MOVE', '0.012')), goal=float(E('GOAL', '2e-4')), longest=int(E('LONGEST', '12000')))
    say(f'ends with value {value:.6f}')


def resume(R, state):
    """(stage, seen, point, a graph stub with its vertices) of a saved state"""
    Z, pt = np.load(state), MW.Point.load(state)

    class Stub:                                              # what marked_work.carry asks of a graph: rows are numbered by the multipliers
        key, nv = Z['key'], len(Z['key'])
        first = c = None
    v, c = Z['row_v'], Z['row_c']
    Stub.first = np.searchsorted(v, np.arange(Stub.nv + 1))
    Stub.c = R.F.torch.as_tensor(c)
    pt.e = np.arange(len(v))
    return int(Z['stage']), dict(phi=Z['seen_phi'].copy(), theta=Z['seen_theta'].copy()), pt, Stub


if __name__ == '__main__':
    whole(*sys.argv[2:]) if sys.argv[1] == 'whole' else main()

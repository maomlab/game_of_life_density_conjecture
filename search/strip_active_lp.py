"""The LP of search/strip_implicit_lp.py solved on its active rows (2026-12-25).

In a solved strip LP under 1 % of the rows carry the dual mass and most of the others are far from tight.  This solves the LP
restricted to a set of rows (its value is a lower bound of the full value), then fixes phi, the window term and eta + EPS_ETA
and relaxes h over ALL rows (Bellman-Ford sweeps on the GPU, from the current h).  If the sweeps settle, every row holds at
eta + EPS_ETA, so the restricted solution is optimal for the full LP up to EPS_ETA and the solver's tolerance.  If not, the
rows that bind at the vertices still moving (they contain the violating cycles) join the set, and it is solved again.
The first set: the max(ACT_MIN, ACT_FRAC of all) rows with the smallest slack at the warm point, and those carrying mass there.
Too small a set can leave the restricted LP unbounded (no dual point on it balances every (state, letter)), so eta >= 0 and
phi and the window term stay within TRUST of the warm point; a bound that is active at the end shows as a gap to the full LP.

Same environment as strip_implicit_lp.py (SKEL_TABLE, WARM, WARM_EDGES, WARM_MU needed), and ACT_MIN=5e6, ACT_FRAC=0.1, TRUST=0.25, EPS_ETA=2e-5,
ACT_ROUNDS=12, SWEEPS=400.  SAVE and CKPT are written for the full LP in the same format.
usage: python3 search/strip_active_lp.py DEPTH"""
import os
import sys
import tempfile

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strip_implicit_lp as L                     # noqa: E402
from gol_density import pdhg                      # noqa: E402

say = L.say


def main():
    depth = int(sys.argv[1])
    torch = pdhg._torch()
    env = os.environ
    W = L.read_classes(env['BASE_CLASSES'])
    tab = L.skeleton(W, depth)
    say(f'{len(W)} windows: K {tab.shape[0]}')
    P, kof = L.pruned(tab)
    with tempfile.TemporaryDirectory(dir=env.get('EDGES_DIR')) as td:
        ed = L.edges(W, P, env.get('EDGES') or os.path.join(td, 'edges'))
    dev = pdhg.pick_devices(None)[:1]
    d0, f8 = dev[0], torch.float64
    mu = L.lift_mu(ed, tab, env['WARM_EDGES'], env['WARM_MU'])
    omega = max(float(np.load(env['WARM_MU'])['omega']), float(env.get('OMEGA_MIN', '0')))
    key, deg, cc, dst = ed['key'], ed['deg'].astype(np.int64), ed['c'], ed['dst']
    src = np.repeat(np.arange(len(deg), dtype=np.int32), deg)
    op = L.ImplicitOp(ed, tab, kof, W, f8, dev)
    say(f'LP: {op.N} rows, {op.nv} columns (h {op.nh}, phi {op.np_}, u {op.nu}) on {dev}')
    f_, d_ = env['WARM'].rsplit(':', 1)
    y = torch.as_tensor(L.lift(op, key, tab, kof, P, W, f_, int(d_)), dtype=f8, device=d0)
    sh, b = op.sh[0], op.b[0]
    slack = b - op.A(y)[0]
    say(f'WARM: worst row violation {-float(slack.min()):.2e}')
    k = int(min(op.N, max(float(env.get('ACT_MIN', '5e6')), float(env.get('ACT_FRAC', '0.1')) * op.N)))
    cut = float(torch.kthvalue(slack.float(), k).values)
    active = (slack <= cut).cpu().numpy() | (mu > 1e-13)
    say(f'first set: slack up to {cut:.3f}')
    del slack
    trust, y00 = float(env.get('TRUST', '0.25')), y.clone()
    eps, vals, done = float(env.get('EPS_ETA', '2e-5')), [], False
    rounds = int(env.get('ACT_ROUNDS', '12'))
    for j in range(rounds):
        idx = np.flatnonzero(active)
        s_, t_ = src[idx], dst[idx]
        touched = np.zeros(len(key), dtype=bool)
        touched[s_] = True
        touched[t_] = True
        verts = np.flatnonzero(touched)
        pos = np.cumsum(touched) - 1
        sub = dict(key=key[verts], deg=np.bincount(pos[s_], minlength=len(verts)), c=cc[idx], dst=pos[t_].astype(np.int32))
        os_ = L.ImplicitOp(sub, tab, kof, W, f8, dev)
        cols = torch.as_tensor(np.concatenate([[0], op.o_h + verts, op.o_p + np.searchsorted(op.full[0], os_.full[0]), op.o_u + np.arange(op.nu)]), device=d0)
        assert (op.full[0][np.searchsorted(op.full[0], os_.full[0])] == os_.full[0]).all()
        lo, hi = torch.full((os_.nv,), -float('inf'), dtype=f8, device=d0), torch.full((os_.nv,), float('inf'), dtype=f8, device=d0)
        lo[0] = 0
        c_ = y00[cols][os_.o_p:]
        lo[os_.o_p:], hi[os_.o_p:] = c_ - trust, c_ + trust
        os_.lo, os_.hi = lo, hi
        res = pdhg.solve_operator_halpern(os_, tol=float(env.get('TOL', '1e-5')), max_iter=int(env.get('MAXIT', '30000')), y0=y[cols].cpu().numpy(), mu0=mu[idx], omega0=omega,
                                          log=lambda m: print(m, flush=True), log_every=float(env.get('LOG_EVERY', '300')), omega_min=float(env.get('OMEGA_MIN', '0')))
        omega = max(res.omega, float(env.get('OMEGA_MIN', '0')))
        y[cols] = torch.as_tensor(res.y, dtype=f8, device=d0)
        mu = np.zeros(op.N)
        mu[idx] = res.mu
        vals.append(res.primal_obj)
        say(f'active {j}: {len(idx)} rows ({100 * len(idx) / op.N:.1f} %), {len(verts)} vertices: value {res.primal_obj:.9f} (dual {res.dual_obj:.9f}, kkt {res.kkt:.1e} after {res.iterations} iterations)')
        at = (y[cols][os_.o_p:] - c_).abs() > trust * 0.999
        say(f'active {j}: {int(at.sum())} potentials at the trust bound')
        del os_
        # relax h over all rows with phi, f fixed and eta raised by eps
        H, ph, F = op.fields(y)
        B = b + (y[0] + eps) - ph.index_select(0, sh['pk']) - ph.index_select(0, sh['pkk']) - F.index_select(0, sh['win'])
        h, n = H.clone(), int(env.get('SWEEPS', '400'))
        moving, to = torch.zeros(op.nh, dtype=torch.bool, device=d0), sh['dst'].long()
        for t in range(n):
            g = h.scatter_reduce(0, to, h.index_select(0, sh['src']) + B, reduce='amin')
            ch = g < h - 1e-10
            m = int(ch.sum())
            h = g
            if t >= n - 40:
                moving |= ch
            if m == 0:
                done = True
                break
        y[op.o_h:op.o_p] = h
        if done:
            say(f'active {j}: all {op.N} rows hold at eta + {eps:.0e} after {t + 1} sweeps')
            break
        new = (moving[to] & (h.index_select(0, to) >= h.index_select(0, sh['src']) + B - 1e-7)).cpu().numpy() & ~active
        say(f'active {j}: {m} vertices still moving after {n} sweeps (largest shift {float((H - h).max()):.1e}); {int(new.sum())} new rows')
        del B
        if not new.any() or (j > 1 and vals[-1] - vals[-2] < 2e-6):
            break
        active |= new
    say(f'eta = {res.primal_obj!r} (dual {res.dual_obj:.9f}, kkt {res.kkt:.2e} after {res.iterations} iterations)' + ('' if done else ' [not all rows settled]'))
    F = op.fields(y)[2]
    if env.get('SAVE'):
        reps, prep, psgn, pzero = op.full
        yn = y.cpu().numpy()
        at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
        phi = np.where((reps[at] == prep) & ~pzero, psgn * yn[op.o_p:op.o_u][at], 0)
        np.savez(env['SAVE'], upside_down=True, eta=float(yn[0]), h=yn[op.o_h:op.o_p].astype(np.float32), key=key, phi=phi.reshape(-1, op.nl), f=F.cpu().numpy(), W=W,
                 mass=op.window_mass([torch.as_tensor(mu, device=d0)]).cpu().numpy(), kkt=res.kkt, dual=res.dual_obj, slack=0.0)
    if env.get('CKPT'):
        np.savez(env['CKPT'], y=y.cpu().numpy(), mu=mu, iterations=res.iterations, omega=omega, kkt=res.kkt, primal=res.primal_obj, dual=res.dual_obj)


if __name__ == '__main__':
    main()

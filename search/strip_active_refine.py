"""State splitting on the active part of the strip graph (2026-12-25): where does the value go with more and more memory?

Rounds of: solve the LP on the current rows; split the states where its dual breaks flip invariance (search/strip_split.py);
keep the BUDGET rows with the smallest slack (and all that carry mass); refine only these.  Because the class of a new state
depends on the last step only, the refined rows over the kept ones are found directly, without exploring the product, and the
primal and dual point lift exactly.  Dropped rows are never put back, so the values are LOWER bounds of the LP of the current
automaton on all rows: if they stay above a positive number whatever the memory, strips of height 3 cannot do better; if they
go to 0, the automaton is worth a check on all rows.  For that every SAVE_EVERY rounds the automaton and the potentials are
written: table_N.npz (SKEL_TABLE of strip_implicit_cert.py and strip_implicit_lp.py) and cert_N.npz (phi, window term, eta).

usage: BASE_CLASSES= [the environment of the starting point] python3 search/strip_active_refine.py EDGES CKPT.npz CERT.npz OUTDIR
env: ROUNDS=40 BUDGET=6e6 GROW=0.6 SHARE=0.97 TOL=1e-5 MAXIT=20000 OMEGA_MIN=1e-4 TRUST=0.5 SAVE_EVERY=5"""
import os
import subprocess
import sys
import tempfile
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strip_implicit_lp as L                     # noqa: E402
import strip_sym as SY                            # noqa: E402
from gol_density import pdhg                      # noqa: E402
from gol_density import strips as S               # noqa: E402
from strip_marked import letter_perms             # noqa: E402

GS, GF = letter_perms(16)
CS, CF = np.array([SY.swap_col(d) for d in range(64)]), np.array([SY.flip_col(d) for d in range(64)])
MAPS = np.stack([np.arange(64), CS, CF, CS[CF]])
T_, B_ = S._topbot()
TOP, BOT = np.asarray(T_, dtype=np.int64), np.array([SY.flip_pair(int(g)) for g in B_], dtype=np.int64)
M25 = np.int64(0x1FFFFFF)
T0 = time.time()
say = lambda m: print(f'{m} ({time.time() - T0:.0f}s)', flush=True)   # noqa: E731


def images(a, b, p, q, sig):
    mk = lambda a, b, k, kk: (a << 56) | (b << 50) | (k << 25) | kk   # noqa: E731
    return np.stack([mk(a, b, p, q), mk(CS[a], CS[b], sig[p], sig[q]), mk(CF[a], CF[b], q, p), mk(CS[CF[a]], CS[CF[b]], sig[q], sig[p])])


def unpack(key):
    k = key.astype(np.int64)
    return k >> 56, (k >> 50) & 63, (k >> 25) & M25, k & M25


def write_graph(pre, g, tab, sig):
    np.array([len(g['key']), len(g['c'])], dtype=np.int64).tofile(pre + '.meta')
    g['key'].astype(np.uint64).tofile(pre + '.key')
    g['deg'].astype(np.uint8).tofile(pre + '.deg')
    g['c'].astype(np.uint8).tofile(pre + '.c')
    g['dst'].astype(np.int32).tofile(pre + '.dst')
    with open(pre + '.tab', 'wb') as fh:
        np.array([len(tab)], dtype=np.int32).tofile(fh)
        tab.astype(np.int32).tofile(fh)
    sig.astype(np.int32).tofile(pre + '.sig')


def restrict(g, keep, extra):
    """The subgraph of the kept rows, without vertices that lost all predecessors or successors; extra: per-vertex and per-row
    arrays to carry along."""
    src = np.repeat(np.arange(len(g['key']), dtype=np.int64), g['deg'].astype(np.int64))
    while True:
        i, o = np.zeros(len(g['key']), dtype=bool), np.zeros(len(g['key']), dtype=bool)
        o[src[keep]] = True
        i[g['dst'][keep]] = True
        k2 = keep & (i & o)[src] & (i & o)[g['dst']]
        if k2.sum() == keep.sum():
            break
        keep = k2
    al = np.zeros(len(g['key']), dtype=bool)
    al[src[keep]] = True
    al[g['dst'][keep]] = True
    pos = np.cumsum(al) - 1
    out = dict(key=g['key'][al], deg=np.bincount(pos[src[keep]], minlength=int(al.sum())), c=g['c'][keep], dst=pos[g['dst'][keep]].astype(np.int32))
    return out, [x[al] for x in extra[0]], [x[keep] for x in extra[1]]


def refine(g, tab, sig, T2, old, sig2, h, mu):
    """The rows over g in the split automaton T2 (old: the state below each new one), with h and mu lifted."""
    K = len(tab)
    rep = np.full(K, -1, dtype=np.int64)
    rep[old[::-1]] = np.arange(len(old))[::-1]
    N = np.where(rep[:, None] >= 0, T2[np.maximum(rep, 0)], -1)              # the new state after an old state and a letter
    src = np.repeat(np.arange(len(g['key']), dtype=np.int64), g['deg'].astype(np.int64))
    a, b, p, q = unpack(g['key'])
    c = g['c'].astype(np.int64)
    t = images(b[src], c, N[p[src], TOP[c]], N[q[src], BOT[c]], sig2).min(axis=0)
    key2, at = np.unique(t, return_inverse=True)
    pi = np.bincount(at.ravel(), mu, len(key2))                               # its mass: the rows leading into it
    a2, b2, p2, q2 = unpack(key2)
    im = images(a2, b2, old[p2], old[q2], sig)
    el, kc = im.argmin(axis=0), im.min(axis=0)
    k0 = g['key'].astype(np.int64)
    i = np.searchsorted(k0, kc)
    assert (k0[np.minimum(i, len(k0) - 1)] == kc).all()
    off = np.concatenate([[0], np.cumsum(g['deg'].astype(np.int64))])
    dg = g['deg'].astype(np.int64)[i]
    s2 = np.repeat(np.arange(len(key2)), dg)
    first = np.concatenate([[0], np.cumsum(dg)])[:-1]
    e = off[i][s2] + (np.arange(len(s2)) - first[s2])                         # the old row below
    c2 = MAPS[el[s2], c[e]]
    t2 = images(b2[s2], c2, T2[p2[s2], TOP[c2]], T2[q2[s2], BOT[c2]], sig2).min(axis=0)
    d2 = np.searchsorted(key2, t2)
    assert (key2[np.minimum(d2, len(key2) - 1)] == t2).all()
    out0 = np.bincount(src, mu, len(k0))
    mu2 = pi[s2] * np.where(out0[i[s2]] > 0, mu[e] / np.maximum(out0[i[s2]], 1e-300), 0)
    return dict(key=key2.astype(np.uint64), deg=dg, c=c2.astype(np.uint8), dst=d2.astype(np.int32)), h[i], mu2


def main():
    pre, ck, cert, out = sys.argv[1:5]
    env = os.environ
    E = lambda k, d: float(env.get(k, d))   # noqa: E731
    os.makedirs(out, exist_ok=True)
    torch = pdhg._torch()
    dev, f8 = pdhg.pick_devices(None)[:1], torch.float64
    W = L.read_classes(env['BASE_CLASSES'])
    rd = lambda e, dt: np.fromfile(f'{pre}.{e}', dtype=dt)   # noqa: E731
    g = dict(key=rd('key', np.uint64), deg=rd('deg', np.uint8).astype(np.int64), c=rd('c', np.uint8), dst=rd('dst', np.int32))
    tab, sig = np.fromfile(pre + '.tab', dtype=np.int32, offset=4).reshape(-1, 16).astype(np.int64), rd('sig', np.int32).astype(np.int64)
    z, zc = np.load(cert), np.load(ck)
    phi, f, eta, h, mu = z['phi'].reshape(-1, 16).astype(np.float64), z['f'].astype(np.float64), float(z['eta']), z['h'].astype(np.float64), np.maximum(zc['mu'], 0)
    omega, budget, trust = max(float(zc['omega']), E('OMEGA_MIN', '1e-4')), int(E('BUDGET', '6e6')), E('TRUST', '0.5')
    lut = L.window_space(W)[0]
    chi = np.array([1 if (x >> 1) & 1 and (x >> 4) & 1 else -1 if not (x >> 1) & 1 and not (x >> 4) & 1 else 0 for x in range(64)])
    say(f'start: {len(g["c"])} rows, {len(tab)} states, eta {eta:.6f}')
    u = None
    for r in range(1, int(E('ROUNDS', '40')) + 1):
        # 1. the rows that matter
        if len(g['c']) > budget:
            src = np.repeat(np.arange(len(g['key']), dtype=np.int64), g['deg'])
            a, b, p, q = unpack(g['key'])
            c = g['c'].astype(np.int64)
            sl = -chi[b[src]] + eta - h[g['dst']] + h[src] - phi[p[src], TOP[c]] - phi[q[src], BOT[c]] - f[lut[(a[src] << 12) | (b[src] << 6) | c]]
            cut = float(np.partition(sl, budget)[budget])
            keep = (sl <= cut) | (mu > 1e-12)
            del a, b, p, q, c, src
            n0 = len(g['c'])
            g, (h,), (mu,) = restrict(g, keep, ([h], [mu]))
            say(f'round {r}: kept {len(g["c"])} of {n0} rows (slack up to {cut:.3f}; worst violation {-float(sl.min()):.1e}), {len(g["key"])} vertices, mass {mu.sum():.6f}')
            del sl, keep
        # 2. split
        with tempfile.TemporaryDirectory(dir=env.get('EDGES_DIR')) as td:
            write_graph(td + '/g', g, tab, sig)
            np.savez(td + '/ck.npz', mu=mu)
            x = subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'strip_split.py'), td + '/g', td + '/ck.npz', td + '/t.npz', '100000000',
                                env.get('SHARE', '0.97'), env.get('GROW', '0.6')], stdout=subprocess.PIPE, text=True, check=True).stdout
            for ln in x.splitlines():
                if 'defect' in ln or 'separable in' in ln or 'splitting' in ln:
                    say('  ' + ln)
            t = np.load(td + '/t.npz')
            T2, old = t['tab'].astype(np.int64), t['old'].astype(np.int64)
        sig2 = L.smap(T2, GS)
        g, h, mu = refine(g, tab, sig, T2, old, sig2, h, mu)
        tab, sig, phi = T2, sig2, phi[old]
        # 3. solve
        op = L.ImplicitOp(g, tab, np.arange(len(tab)), W, f8, dev)
        reps, prep, psgn, pzero = op.full
        y0 = np.zeros(op.nv)
        y0[0], y0[op.o_h:op.o_p], y0[op.o_p:op.o_u] = eta, h, phi.reshape(-1)[reps]
        if u is None:
            n_, d_ = np.zeros(op.nu), np.zeros(op.nu)
            big = op.pv.cpu().numpy() > 0
            rr, cc = op.pr.cpu().numpy()[big], op.pc.cpu().numpy()[big]
            np.add.at(n_, cc, f[rr])
            np.add.at(d_, cc, 1)
            u = n_ / np.maximum(d_, 1)
        y0[op.o_u:] = u
        lo, hi = torch.full((op.nv,), -float('inf'), dtype=f8, device=dev[0]), torch.full((op.nv,), float('inf'), dtype=f8, device=dev[0])
        c_ = torch.as_tensor(y0[op.o_p:], device=dev[0])
        lo[0], lo[op.o_p:], hi[op.o_p:] = 0, c_ - trust, c_ + trust
        op.lo, op.hi = lo, hi
        res = pdhg.solve_operator_halpern(op, tol=E('TOL', '1e-5'), max_iter=int(E('MAXIT', '20000')), y0=y0, mu0=mu, omega0=omega, omega_min=E('OMEGA_MIN', '1e-4'),
                                          log=lambda m: print(m, flush=True), log_every=E('LOG_EVERY', '600'))
        omega = max(res.omega, E('OMEGA_MIN', '1e-4'))
        y = res.y
        nb = int((np.abs(y[op.o_p:] - y0[op.o_p:]) > 0.999 * trust).sum())
        at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
        phi = np.where(pzero, 0, np.where(reps[at] == prep, psgn * y[op.o_p:op.o_u][at], phi.reshape(-1))).reshape(-1, 16)
        f = op.fields(torch.as_tensor(y, dtype=f8, device=dev[0]))[2].cpu().numpy()
        eta, h, u, mu = float(y[0]), y[op.o_h:op.o_p].copy(), y[op.o_u:].copy(), np.maximum(res.mu, 0)
        say(f'round {r}: {len(tab)} states, {op.N} rows: value {res.primal_obj:.6f} (dual {res.dual_obj:.6f}, kkt {res.kkt:.1e} after {res.iterations} iterations; {nb} potentials at the trust bound)')
        del op, lo, hi, c_
        torch.cuda.empty_cache()
        if r % int(E('SAVE_EVERY', '5')) == 0:
            np.savez_compressed(f'{out}/table_{r}.npz', tab=tab.astype(np.int32), old=np.zeros(1, dtype=np.int32))
            np.savez(f'{out}/cert_{r}.npz', upside_down=True, eta=eta, phi=phi, f=f, W=W, kkt=res.kkt, dual=res.dual_obj)
        if eta < 1e-6 and res.dual_obj < 1e-6:
            say('the restricted value is 0')
            np.savez_compressed(f'{out}/table_{r}.npz', tab=tab.astype(np.int32), old=np.zeros(1, dtype=np.int32))
            np.savez(f'{out}/cert_{r}.npz', upside_down=True, eta=eta, phi=phi, f=f, W=W, kkt=res.kkt, dual=res.dual_obj)
            break


if __name__ == '__main__':
    main()

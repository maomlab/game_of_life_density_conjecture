"""Is psi on 3 x 3 blocks enough for all periods?  Lower bounds from large tori, by annealing on the GPU (2026-12-26).

With unlimited memory a certificate with the coupling in time (search/strip_time_lp.py) proves the largest density of a mixture of configurations x whose 3 x 3 block frequencies are those of F(x).
search/time_coupling_tori.py goes through all configurations of a small torus; here the pricing step (the torus with the largest mean of x + F(x) - 1 + psi(block of x) - psi(block of F(x))) is a
parallel Metropolis search over many tori.  A mixture above 1/2 shows that this psi cannot prove the conjecture, whatever the memory; none found shows nothing.

A cell's term depends on x within distance 2, so single flips on a grid of spacing >= 5 are accepted one by one, exactly.
The pool starts with random tori, what they run into, and every tiling by a torus of at most 16 cells whose sides divide N and M.  PSI=point.npz: the psi of an all-period solution is priced too, in every round.
Prices: a third of the chains use the master's psi, a third its running mean, a third PSI's.
MU=x: every window (x, F(x)) that no period-2 configuration has is worth x more.  A mixture above 1/2 then means that such a window costs less than x in the plane: the price of a defect.
usage: python3 search/time_coupling_anneal.py N M ROUNDS [CHAINS=8192] [SWEEPS=150] [SEED=0] [OUT.npz]"""
import os
import sys
import time

import numpy as np
import torch
from scipy.optimize import linprog

sys.path[:0] = [os.path.dirname(os.path.abspath(__file__)), os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src')]
from time_coupling_tori import CL  # noqa: E402

NC = int(CL.max()) + 1
BIG = float(os.environ.get('BIG', '1.5'))


def step(x):
    r = torch.roll(x, 1, 1) + x + torch.roll(x, -1, 1)
    n = torch.roll(r, 1, 2) + r + torch.roll(r, -1, 2) - x
    return ((n == 3) | ((x == 1) & (n == 2))).to(x.dtype)


def block(x):
    """Code of the 3 x 3 block, bit r + 3 i as in time_coupling_tori (rows r = 0 .. 2, columns i = 0 .. 2)."""
    c = torch.roll(x, 1, 1).long() | x.long() << 1 | torch.roll(x, -1, 1).long() << 2
    return torch.roll(c, 1, 2) | c << 3 | torch.roll(c, -1, 2) << 6


def outside():
    """[512, 512]: 1 where (block of x, block of F(x)) is a window that period 2 forbids; blocks as in block()."""
    from gol_density import pairwin
    adm, c = pairwin.admissible_table(), np.arange(pairwin.NCODES)
    b = [sum(((c >> pairwin.bit_index(i, j, t)) & 1) << ((j + 1) + 3 * (i + 1)) for i in (-1, 0, 1) for j in (-1, 0, 1)) for t in (0, 1)]
    out = np.zeros((512, 512), dtype=np.float32)
    out[b[0], b[1]] = ~adm
    return out


def main():
    n, m, rounds = map(int, sys.argv[1:4])
    chains, sweeps, seed = (int(sys.argv[i]) if len(sys.argv) > i else d for i, d in ((4, 8192), (5, 150), (6, 0)))
    dev = 'cuda' if torch.cuda.is_available() else 'cpu'
    g = torch.Generator(dev).manual_seed(seed)
    rng = np.random.default_rng(seed)
    kn, km = n // max(k for k in range(1, n // 5 + 1) if n % k == 0), m // max(k for k in range(1, m // 5 + 1) if m % k == 0)      # spacing of the flips
    cls = torch.as_tensor(CL, device=dev)
    mu, bad = float(os.environ.get('MU', '0')), torch.as_tensor(outside(), device=dev).flatten()
    pool = {}                                              # (chi, difference of the block frequencies, windows outside period 2) -> a torus

    def add(x):
        y = step(x)
        a, b = cls[block(x)].flatten(1), cls[block(y)].flatten(1)
        d = torch.zeros((len(x), NC), device=dev).scatter_add_(1, a, torch.ones_like(a, dtype=torch.float32))
        d.scatter_add_(1, b, -torch.ones_like(b, dtype=torch.float32))
        chi = (x.long() + y.long() - 1).sum((1, 2))
        nb = bad[block(x) * 512 + block(y)].sum((1, 2)).long()
        new = 0
        for c, v, p, q in zip(chi.tolist(), d.to(torch.int16).cpu().numpy(), x.cpu().numpy(), nb.tolist()):
            k = (c, v.tobytes(), q)
            if k not in pool:
                pool[k], new = p.copy(), new + 1
        return new

    def master():
        ks = list(pool)
        chi = np.array([k[0] + mu * k[2] for k in ks]) / (n * m)
        A = np.stack([np.frombuffer(k[1], dtype=np.int16) for k in ks], axis=1) / (n * m)
        # max chi l - BIG |A l|_1: psi bounded by BIG
        r = linprog(np.concatenate([-chi, np.full(2 * NC, BIG)]), A_eq=np.block([[A, np.eye(NC), -np.eye(NC)], [np.ones((1, len(ks))), np.zeros((1, 2 * NC))]]),
                    b_eq=np.append(np.zeros(NC), 1.0), method='highs')
        lam = r.x[:len(ks)]
        return -r.fun, r.eqlin.marginals[:NC], lam, ks, float(np.abs(A @ lam).sum())
    x0 = (torch.rand((2048, n, m), device=dev, generator=g) < torch.rand((2048, 1, 1), device=dev, generator=g) * .8).to(torch.int8)
    for _ in range(30):
        add(x0)
        x0 = step(x0)
    for a in range(3, n + 1):
        for b in range(3, m + 1):
            if n % a == 0 and m % b == 0 and a * b <= 16:
                q = torch.arange(1 << (a * b), device=dev)
                q = torch.stack([(q >> k) & 1 for k in range(a * b)], 1).view(-1, a, b).to(torch.int8)
                for z in q.split(4096):
                    add(z.repeat(1, n // a, m // b))
    given = np.load(os.environ['PSI'])['u'][-NC:] if os.environ.get('PSI') else np.zeros(NC)
    mean = given.copy()
    t0 = time.time()
    keep = None
    for it in range(1, rounds + 1):
        val, psi, lam, ks, miss = master()
        mean = .7 * mean + .3 * psi
        ps = torch.as_tensor(np.concatenate([p[CL] for p in (psi, mean, given)]), dtype=torch.float32, device=dev)
        off = (torch.arange(chains, device=dev) % 3 * 512)[:, None, None]
        term = lambda x: (lambda y, a, b: x.float() + y.float() - 1 + ps[a + off] - ps[b + off] + mu * bad[a * 512 + b])(*(lambda y: (y, block(x), block(y)))(step(x)))   # noqa: E731
        sup = [pool[k] for k, w in zip(ks, lam) if w > 1e-9]
        x = (torch.rand((chains, n, m), device=dev, generator=g) < .5).to(torch.int8)
        h = chains // 2                                    # half the chains start from tori of the mixture and from the best ones of the round before
        old = torch.as_tensor(np.stack(sup), device=dev)
        old = old if keep is None else torch.cat([old, keep])
        x[:h] = old[torch.randint(len(old), (h,), device=dev, generator=g)]
        hot = torch.rand(chains, device=dev, generator=g) * .4 + .1
        hot[:h] *= .5
        e, best, bx = term(x), torch.full((chains,), -9., device=dev), x.clone()
        steps = sweeps * kn * km
        for s in range(steps):
            T = (hot * (.03 / hot) ** (s / steps))[:, None, None]
            i, j = int(rng.integers(kn)), int(rng.integers(km))
            z = x.clone()
            z[:, i::kn, j::km] ^= 1
            f = term(z)
            d = torch.roll(f - e, (kn // 2 - i, km // 2 - j), (1, 2)).view(chains, n // kn, kn, m // km, km).sum((2, 4))
            ok = torch.rand(d.shape, device=dev, generator=g) < torch.exp(torch.clamp(d / T, max=0.))
            x[:, i::kn, j::km] ^= ok.to(torch.int8)
            e = term(x)
            tot = e.mean((1, 2))
            up = tot > best
            best = torch.where(up, tot, best)
            bx[up] = x[up]
        o = torch.cat([3 * torch.argsort(-best[k::3])[:600] + k for k in range(3)])
        keep = bx[torch.cat([o[600 * k:600 * k + 100] for k in range(3)])]
        new = add(bx[o])
        print(f'{n} x {m}: round {it}, mixture density {(1 + val) / 2:.6f} ({len(sup)} tori, missed {miss:.1e}; outside windows {sum(w * k[2] for k, w in zip(ks, lam)) / (n * m):.4f}, mean chi {sum(w * k[0] for k, w in zip(ks, lam)) / (n * m):.5f}), best torus for the psi of the master, the mean and PSI {" ".join(f"{(1 + float(best[k::3].max())) / 2:.6f}" for k in range(3))}, {new} new, pool {len(pool)} ({time.time() - t0:.0f}s)', flush=True)
        if len(sys.argv) > 7:
            np.savez_compressed(sys.argv[7], psi=psi, value=val, tori=np.stack(sup), weights=lam[lam > 1e-9])
        if len(pool) > 90000:                              # keep the columns near the optimum
            red = np.array([k[0] + mu * k[2] for k in ks]) / (n * m) + psi @ (np.stack([np.frombuffer(k[1], dtype=np.int16) for k in ks], axis=1) / (n * m))
            for q in np.argsort(red)[:len(ks) // 2]:
                pool.pop(ks[q])


if __name__ == '__main__':
    main()

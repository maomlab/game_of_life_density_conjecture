"""csrc/tight_point.cpp on the card (2027-01-01): which rows of A x <= b every solution holds with equality, and a point at which these are equal and all others have slack EPS, by Newton steps on
the active rows.  The same method with the same numbers; the description is there.  The inner steps (LSMR) are two products with a sparse matrix each, so the card takes them about as fast as it can
read its memory.  Nothing here is proof.

usage: tight_card.py IN OUT [SECONDS]        the files of tight_point; or settle(...) from search/marked_exact.py"""
import math
import sys
import time

import numpy as np


def lsmr(t, B, Bt, g, tol, most):
    """LSMR (Fong, Saunders 2011) for min |B x - g|: (x, steps)"""
    x = t.zeros(B.shape[1], dtype=t.float64, device=g.device)
    beta = float(g.norm())
    if beta == 0:
        return x, 0
    normb, u = beta, g / beta
    v = Bt @ u
    alpha = float(v.norm())
    if alpha == 0:
        return x, 0
    v /= alpha
    h, hb = v.clone(), t.zeros_like(v)
    zb, ab, rho, rhob, cb, sb, bdd, bd, rdo, tto, tht, zeta, nA2 = alpha * beta, alpha, 1.0, 1.0, 1.0, 0.0, beta, 0.0, 1.0, 0.0, 0.0, 0.0, alpha * alpha

    def rot(a, b):
        r = math.hypot(a, b)
        return (1.0, 0.0, 0.0) if r == 0 else (a / r, b / r, r)
    for it in range(1, most + 1):
        u = (B @ v).sub_(u, alpha=alpha)
        beta = float(u.norm())
        if beta > 0:
            u /= beta
        v = (Bt @ u).sub_(v, alpha=beta)
        alpha = float(v.norm())
        if alpha > 0:
            v /= alpha
        rold = rho
        c, s, rho = rot(ab, beta)
        thn, ab = s * alpha, c * alpha
        rbo, zo, thb = rhob, zeta, sb * rho
        cb, sb, rhob = rot(cb * rho, thn)
        zeta, zb = cb * zb, -sb * zb
        hb.mul_(-thb * rho / (rold * rbo)).add_(h)
        x.add_(hb, alpha=zeta / (rho * rhob))
        h.mul_(-thn / rho).add_(v)
        bh, bdd = c * bdd, -s * bdd
        tho = tht
        co, so, rto = rot(rdo, thb)
        tht, rdo = so * rhob, co * rhob
        bd = -so * bd + co * bh
        tto = (zo - tho * tto) / rto
        td = (zeta - tht * tto) / rdo
        nr = math.sqrt((bd - td) ** 2 + bdd * bdd)
        nA2 += beta * beta
        nA = math.sqrt(nA2)
        nA2 += alpha * alpha
        if nr <= 0 or alpha == 0 or abs(zb) <= tol * nA * nr or (it % 50 == 0 and nr <= tol * (normb + nA * float(x.norm()))):
            return x, it
    return x, most


def settle(ptr, col, val, b, x, T, eps, seconds=3600, early=1e-3, sure=0.05, W=10.0, inner=20000, device='cuda:0', say=print):
    """(code, x, mu, T): 0 the minimum is 0 (to what the exact solution needs), 1 out of time, 4 no further row although the minimum is above 0"""
    import torch as t
    t0, n, m = time.time(), len(x), len(b)
    cp = lambda a, d: t.as_tensor(np.ascontiguousarray(a), device=device).to(d)   # noqa: E731
    it_ = t.int32 if len(col) < 1 << 31 else t.int64
    ptr, col, val, b, x, T = cp(ptr, t.int64), cp(col, it_), cp(val, t.float32), cp(b, t.float64), cp(x, t.float64).clone(), cp(T, t.bool).clone()
    lens = ptr[1:] - ptr[:-1]
    row = t.repeat_interleave(t.arange(m, device=device, dtype=it_), lens)
    PART = 1 << 26

    def mul(y):                                              # in pieces: 12 bytes an entry would not fit for large problems
        out = t.zeros(m, dtype=t.float64, device=device)
        for a in range(0, len(col), PART):
            out.index_add_(0, row[a:a + PART], y[col[a:a + PART]] * val[a:a + PART])
        return out

    def F(r):
        return 0.5 * float(t.where(T, W * r, (r + eps).clamp_(min=0)).square_().sum())

    def near(r):
        return float(t.where(T, r.abs() / (1e-5 * eps), (r + eps) / (0.005 * eps)).max()) < 1
    r, its, code = mul(x).sub_(b), 0, 1
    f1 = F(r)
    say(f'{m} rows x {n} columns, slack {eps:g}; {int(T.sum())} rows tight from the start')
    for outer in range(200):
        tol, small = 1e-5, False
        for k in range(1000):
            act = T | (r > -eps * (1 + 1e-7))
            e = act[row].nonzero().ravel()                   # the entries of the active rows
            new = t.cumsum(act, 0, dtype=t.int64) - 1
            ri, ci, ms = new[row[e]], col[e].long(), int(act.sum())
            used = t.zeros(n, dtype=t.bool, device=device)
            used[ci] = True
            cols = used.nonzero().ravel()
            num = t.cumsum(used, 0, dtype=t.int64) - 1
            ci, Ta = num[ci], T[act]
            v = val[e].double() * t.where(Ta, W, 1.0)[ri]
            w = t.zeros(len(cols), dtype=t.float64, device=device).index_add_(0, ci, v * v).clamp_(min=1e-300).rsqrt_()
            v *= w[ci]
            crow = lambda i, size: t.cat([t.zeros(1, dtype=t.int64, device=device), t.cumsum(t.bincount(i, minlength=size), 0)])   # noqa: E731
            B = t.sparse_csr_tensor(crow(ri, ms).to(it_), ci.to(it_), v, (ms, len(cols)))
            o = t.sort(ci, stable=True)[1]
            Bt = t.sparse_csr_tensor(crow(ci, len(cols)).to(it_), ri[o].to(it_), v[o], (len(cols), ms))
            del e, new, used, num, ri, ci, v, o
            ra = r[act]
            g = -t.where(Ta, W * ra, ra + eps)
            dx, i = lsmr(t, B, Bt, g, tol, inner)
            its += i
            nc = len(cols)
            d = t.zeros(n, dtype=t.float64, device=device)
            d[cols] = dx * w
            del B, Bt, dx, w, cols, g, ra, act
            Ad = mul(d)
            q = (T | (r + eps + 4 * Ad.clamp(min=0) > 0)).nonzero().ravel()
            Aq, Tq = Ad[q], T[q]
            rq, c = t.where(Tq, r[q], r[q] + eps), t.where(Tq, W * W, 1.0)
            lo, hi, a = 0.0, 4.0, 0.0
            for _ in range(40):
                a = (lo + hi) / 2
                y = rq + a * Aq
                if float((c * Aq * t.where(Tq, y, y.clamp(min=0))).sum()) > 0:
                    hi = a
                else:
                    lo = a
            if abs(a - 1) < 1e-3 and tol < 1e-9:
                a = 1.0
            x.add_(d, alpha=a)
            del d, Ad, q, Aq, Tq, rq, c
            r = mul(x).sub_(b)
            f0, f1 = f1, F(r)
            small = f1 < 1e-24 * W * W * max(1.0, int(T.sum()) / 2e4) or near(r)
            say(f'  {outer}.{k}: {ms} active x {nc}, {i} steps of LSMR to {tol:.0e}, length {a:.4g}, f {f0:.3e} -> {f1:.3e} ({time.time() - t0:.0f}s)')
            if small or time.time() - t0 > seconds:
                break
            last = f0 - f1 < early * f0
            if tol < 1e-9 and last:
                break
            if abs(a - 1) < 0.1 or last:
                tol = 1e-12
        stop = small or time.time() - t0 > seconds
        mu = t.where(T, W * W * r, (r + eps).clamp(min=0))
        new = ~T & (mu > sure * eps) & (not stop)
        nn = int(new.sum())
        say(f'{outer}: f {f1:.3e}, mu.b {float(mu @ b):.2e}, sum of mu {float(mu.sum()):.2e}; {int(T.sum())} rows tight + {nn}; {its} steps of LSMR ({time.time() - t0:.0f}s)')
        T |= new
        if small:
            code = 0
            break
        if stop:
            break
        if not nn:
            if early <= 1e-7:
                code = 4
                break
            early, sure = 1e-7, 1e-3                         # none that is clear: now exactly
        f1 = F(r)
    big, off = float(r[T].abs().max()) if bool(T.any()) else 0.0, float(r[~T].max())
    say(f'{"NOT SETTLED" if code else "settled"}: {int(T.sum())} rows tight, |r| there at most {big:.1e}; the others have slack at least {-off / eps:.6f} of {eps:g} ({time.time() - t0:.0f}s)')
    return code, x.cpu().numpy(), mu.cpu().numpy(), T.cpu().numpy()


def main():
    with open(sys.argv[1], 'rb') as f:
        m, n, nz = (int(v) for v in np.fromfile(f, np.int64, 3))
        eps = float(np.fromfile(f, np.float64, 1)[0])
        ptr, col, val, b, x, T = (np.fromfile(f, d, k) for d, k in ((np.int64, m + 1), (np.int32, nz), (np.int16, nz), (np.float64, m), (np.float64, n), (np.uint8, m)))
    import torch
    code, x, mu, T = settle(ptr, col, val, b, x, T if len(T) else np.zeros(m, np.uint8), eps, float(sys.argv[3]) if len(sys.argv) > 3 else 3600,
                            device='cuda:0' if torch.cuda.is_available() else 'cpu', say=lambda s: print(s, flush=True))
    with open(sys.argv[2], 'wb') as f:
        x.tofile(f), mu.tofile(f), T.astype(np.uint8).tofile(f)
    sys.exit(code)


if __name__ == '__main__':
    main()

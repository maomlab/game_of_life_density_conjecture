"""The strip LP for all periods on windows of THREE generations (x, y = F(x), z = F(y)), without memory beyond the window, against the same with two (2026-12-26).

With three generations the coupling in time may be any function of the pair (block of x, block of F(x)) minus the same of (F(x), F(F(x))): 94 592 values in place of the 512 of a block of x alone.
Rows: 18 966 720 triples of 3 x 3 blocks (both steps possible), 9 501 116 after the vertical flip; h on two columns, phi on three letters of a row pair, the rotation's coupling on the first pair.
Result: 0.03226 with three, 0.03225 with two generations.  That is 1/31, the value of period 2 itself without memory, so no version can give less here:
the test does not tell whether a third generation helps on larger tables (corrected 2026-12-26, 22:00).

usage: strip_three_generations.py 2|3     TOL, MAXIT, GPU_LOCK=file"""
import fcntl
import os
import sys

import numpy as np
import scipy.sparse as sp

sys.path[:0] = ['search', 'src']
import strip_time_lp as T  # noqa: E402
from gol_density import pdhg  # noqa: E402
G = int(sys.argv[1]); say = T.say
ok, x, y = T.windows('all')
code, gens, orbits = T.generators(x, y, ok, False)
X, Y = x.ravel()[code].astype(np.int64), y.ravel()[code].astype(np.int64); n2 = len(code)
if G == 3:
    o = np.argsort(X, kind='stable'); st = np.searchsorted(X[o], np.arange(513)); d = np.diff(st)[Y]
    w1 = np.repeat(np.arange(n2), d); rk = np.arange(d.sum()) - np.repeat(np.concatenate([[0], np.cumsum(d)[:-1]]), d); w2 = o[st[Y][w1] + rk]
    B = np.stack([X[w1], Y[w1], Y[w2]])
else:
    w1 = np.arange(n2); w2 = None; B = np.stack([X, Y])
# folding by the vertical flip: keep the rows whose code is the least of the two
flip = np.array([sum(((q >> (r + 3 * i)) & 1) << (2 - r + 3 * i) for i in range(3) for r in range(3)) for q in range(512)])
c0, c1 = sum(B[g] << (9 * g) for g in range(G)), sum(flip[B[g]] << (9 * g) for g in range(G))
k = np.flatnonzero(c0 <= c1); say(f'{len(c0)} rows, {len(k)} after the flip')
B, w1 = B[:, k], w1[k]; w2 = None if w2 is None else w2[k]
N = len(k); L = [sum(((B[g] >> (3 * i)) & 7) << (3 * g) for g in range(G)) for i in range(3)]     # the letters: columns of 3 bits per generation
fl3 = np.array([(q & 1) << 2 | q & 2 | q >> 2 for q in range(8)]); fL = np.array([sum(fl3[(q >> (3 * g)) & 7] << (3 * g) for g in range(G)) for q in range(8 ** G)])
rows, cols, vals, nc = [], [], [], 0
def put(col, val):
    rows.append(np.arange(N, dtype=np.int32)); cols.append((nc + col).astype(np.int32)); vals.append(np.broadcast_to(np.float32(val), N) if np.isscalar(val) else val.astype(np.float32))
def tel(a, b, size, fold):
    """g(a) - g(b), g even under fold"""
    global nc
    f = np.minimum(np.arange(size), fold); put(f[a], 1.0); put(f[b], -1.0); nc += size
v = lambda a, b: a * 8 ** G + b
tel(v(L[1], L[2]), v(L[0], L[1]), 64 ** G, v(np.repeat(fL, 8 ** G), np.tile(fL, 8 ** G)))
tp = lambda l: sum(((l >> (3 * g)) & 3) << (2 * g) for g in range(G)); bt = lambda l: sum(((l >> (3 * g + 1)) & 3) << (2 * g) for g in range(G))
p = 4 ** G; wt, wb = (sum(f(L[i]) * p ** (2 - i) for i in range(3)) for f in (tp, bt))
sw = np.array([sum((((q >> (2 * g)) & 1) << 1 | (q >> (2 * g + 1)) & 1) << (2 * g) for g in range(G)) for q in range(p)])
fw = np.zeros(p ** 3, dtype=np.int64); q = np.arange(p ** 3)
for i in range(3): fw += sw[q // p ** i % p] * p ** i
r = np.minimum(q, fw); s = np.where(q < fw, 1.0, np.where(q > fw, -1.0, 0.0))            # phi is odd under the flip
put(r[wt], s[wt]); put(r[wb], -s[wb]); nc += p ** 3
idx = np.full(1 << 18, -1, dtype=np.int64); idx[X | Y << 9] = np.arange(n2); fl2 = idx[flip[X] | flip[Y] << 9]
rep = np.minimum(np.arange(n2), fl2)
g = gens[0]                                            # f even under the flip: the mean of the rotation's coboundary at w and at the flipped w (that of the flip itself drops out)
put(g[w1], 0.5); put(w1, -0.5); put(g[fl2[w1]], 0.5); put(fl2[w1], -0.5); nc += n2
if G == 3: tel(w1, w2, n2, fl2)
else: tel(X[w1], Y[w1], 512, flip)
put(np.zeros(N, dtype=np.int64), -1.0); nc += 1
A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nc)); A.eliminate_zeros(); del rows, cols, vals
chi = ((B[0] >> 4) & 1) + ((B[1] >> 4) & 1) - 1.0
used = np.diff(A.tocsc().indptr) > 0; A = A[:, used]; cost = np.zeros(A.shape[1]); cost[-1] = 1
say(f'LP: {N} rows, {A.shape[1]} columns, {A.nnz} entries')
if os.environ.get('GPU_LOCK'):
    lk = open(os.environ['GPU_LOCK'], 'a')
    fcntl.flock(lk, fcntl.LOCK_EX)
op = pdhg.SparseOperator(A, -chi, cost)
res = pdhg.solve_operator_halpern(op, tol=float(os.environ.get('TOL', '3e-5')), max_iter=int(os.environ.get('MAXIT', '60000')), log=lambda m: print(m, flush=True), log_every=15.0)
u = res.y; say(f'{G} generations: eta {u[-1]:.7f}, dual {res.dual_obj:.7f}, kkt {res.kkt:.1e} after {res.iterations} iterations, worst violation {float((A @ u + chi).max()):.1e}')

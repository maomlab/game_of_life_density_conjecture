"""Benchmark: the vertical-period density certificate checked by bitsliced big-Nat operations in the
Lean kernel (GMP), instead of one pattern at a time.

An edge of the column graph for vertical period p is three columns L, M, R of p cells in both
generations (column bit 2r + t: row r, generation t).  It is valid when Life holds at every middle
cell in both directions and every side cell that is live in the next generation has at most 3 live
neighbours among the 5 visible ones (exactly the admissible cyclic 3 x p words).  The certificate is
the Bellman-Ford potential h on column pairs: live(M) - p + h(L, M) - h(M, R) <= 0 on every valid
edge.  For each middle column M the Lean check works on all 2^(4p) pairs (L, R) at once: slot
s = L + 2^(2p) R, one bit per slot; L and R cells are the bitslice masks var i, M cells are constants,
Life is a gate circuit of land/lor/xor, h(L, M) enters as threshold tables repeated over R and
h(M, R) as threshold tables spread over L.  The theorem for M is valid M &&& violation M = 0.
usage (from search/): [PART=i,n] [BATCH=b] [PERTURB=1] python3 bitslice_vper.py P OUT.lean [MS]
       (MS: an evenly spaced sample of middle columns; PART: every n-th from i; PERTURB breaks one tight
       edge, to see the kernel reject it)"""
import sys
import numpy as np
from p2_family_core import tables
from p2_thin_colgen import row_codes
from p2_vperiod import cyclic_words

p, out = int(sys.argv[1]), sys.argv[2]
C = 2 * p                        # bits per column
W3, ok, adm = tables()
code = row_codes()
w = cyclic_words(adm[code], p)
cols = [np.zeros(len(w), dtype=np.int64) for _ in range(3)]
for r in range(p):
    for d in range(3):
        for t in range(2):
            cols[d] |= ((w[:, r] >> (d + 3 * t)) & 1) << (2 * r + t)
L, M, R = cols
live = np.array([bin(m).count('1') for m in range(1 << C)])
print(f"p = {p}: {len(w)} valid edges", flush=True)

# --- the validity predicate in numpy (same definition as the Lean circuit) ---------------------
def bit(x, r, t):
    return (x >> (2 * (r % p) + t)) & 1

def valid_np(L, M, R):
    ok_ = np.ones(np.broadcast(L, M, R).shape, dtype=bool)
    for r in range(p):
        for t in range(2):
            n = (bit(L, r - 1, t) + bit(L, r, t) + bit(L, r + 1, t) + bit(M, r - 1, t) + bit(M, r + 1, t)
                 + bit(R, r - 1, t) + bit(R, r, t) + bit(R, r + 1, t))
            a = bit(M, r, t)
            nxt = (n == 3) | ((a == 1) & (n == 2))
            ok_ &= nxt == (bit(M, r, 1 - t) == 1)
            for S in (L, R):
                v = bit(S, r - 1, t) + bit(S, r + 1, t) + bit(M, r - 1, t) + bit(M, r, t) + bit(M, r + 1, t)
                ok_ &= ~((bit(S, r, 1 - t) == 1) & (v >= 4))
    return ok_

assert valid_np(L, M, R).all()
if p <= 5:                       # the definition gives exactly the admissible words
    s = np.arange(1 << (2 * C), dtype=np.int64)
    cnt = sum(int(valid_np(s & ((1 << C) - 1), np.int64(m), s >> C).sum()) for m in range(1 << C))
    assert cnt == len(w), (cnt, len(w))
    print(f"  brute force over all (L, M, R): {cnt} valid edges, same set size", flush=True)

# --- Bellman-Ford potential on column pairs ----------------------------------------------------
kL, kR = L | (M << C), M | (R << C)
uk, inv = np.unique(np.r_[kL, kR], return_inverse=True)
src, dst, wt = inv[:len(w)], inv[len(w):], live[M] - p
o = np.argsort(dst, kind='stable')
src, dst, wt = src[o], dst[o], wt[o]
st = np.flatnonzero(np.r_[True, dst[1:] != dst[:-1]])
tg = dst[st]
h = np.zeros(len(uk), dtype=np.int64)
for it in range(100000):
    best = np.maximum.reduceat(h[src] + wt, st)
    g = best > h[tg]
    if not g.any():
        break
    h[tg[g]] = best[g]
hmax = int(h.max())
H = np.zeros(1 << (2 * C), dtype=np.int64)          # h on all pairs (0 off the graph)
H[uk] = h
if __import__('os').environ.get('PERTURB'):     # break the certificate on one tight edge (test)
    tight = np.flatnonzero((live[M] - p + H[kL] - H[kR] == 0) & (H[kR] >= 1))
    e = tight[len(tight) // 2]
    H[kR[e]] -= 1
    print(f"  PERTURBED: h(M, R) - 1 at M = {M[e]}, R = {R[e]}", flush=True)
else:
    assert (live[M] - p + H[kL] - H[kR] <= 0).all()
print(f"  potential: {it} rounds, values 0..{hmax}", flush=True)

# --- the Lean circuit ----------------------------------------------------------------------------
gates, memo = [], {}

def g(op, a, b=None):
    key = (op, a, b) if op == 'not' else (op,) + tuple(sorted((a, b)))
    if key not in memo:
        memo[key] = f"g{len(gates)}"
        gates.append((memo[key], op, a, b))
    return memo[key]

def xor(a, b): return g('xor', a, b)
def and_(a, b): return g('and', a, b)
def or_(a, b): return g('or', a, b)
def not_(a): return g('not', a)

def var(col, r, t):
    k = 2 * (r % p) + t
    return {0: f"(var {k})", 1: f"(cst M {k})", 2: f"(var {C + k})"}[col]

def sum_bits(bits, nbits):
    """Sum of single bits modulo 2^nbits, by carry-save compression: [s0, s1, ...]."""
    cols_ = {0: list(bits)}
    out_ = []
    for wgt in range(nbits):
        c = cols_.get(wgt, [])
        while len(c) > 1:
            if len(c) >= 3:
                a, b, d = c.pop(), c.pop(), c.pop()
                ab = xor(a, b)
                c.insert(0, xor(ab, d))
                if wgt + 1 < nbits:
                    cols_.setdefault(wgt + 1, []).append(or_(and_(a, b), and_(d, ab)))
            else:
                a, b = c.pop(), c.pop()
                c.insert(0, xor(a, b))
                if wgt + 1 < nbits:
                    cols_.setdefault(wgt + 1, []).append(and_(a, b))
        out_.append(c[0] if c else None)
    return out_

conds = []
for r in range(p):
    for t in range(2):
        s0, s1, s2 = sum_bits([var(0, r - 1, t), var(0, r, t), var(0, r + 1, t), var(1, r - 1, t),
                               var(1, r + 1, t), var(2, r - 1, t), var(2, r, t), var(2, r + 1, t)], 3)
        nxt = and_(and_(s1, not_(s2)), or_(s0, var(1, r, t)))
        conds.append(xor(nxt, var(1, r, 1 - t)))                 # 1 where Life fails
        for side in (0, 2):
            v = sum_bits([var(side, r - 1, t), var(side, r + 1, t), var(1, r - 1, t), var(1, r, t),
                          var(1, r + 1, t)], 3)
            conds.append(and_(var(side, r, 1 - t), v[2]))         # 1 where the side cell fails
bad = conds[0]
for c in conds[1:]:
    bad = or_(bad, c)
OP = {'and': '&&&', 'or': '|||', 'xor': '^^^'}
body = []
for name, op, a, b in gates:
    body.append(f"  let {name} := {a} ^^^ ones" if op == 'not' else f"  let {name} := {a} {OP[op]} {b}")
print(f"  circuit: {len(gates)} gates", flush=True)

# --- per-M data ------------------------------------------------------------------------------------
ms = list(range(1 << C))
if __import__('os').environ.get('PART'):          # PART=i,n: the middle columns i, i + n, ...
    i_, n_ = map(int, __import__('os').environ['PART'].split(','))
    ms = ms[i_::n_]
elif len(sys.argv) > 3:
    k = int(sys.argv[3])
    ms = ms[::max(1, len(ms) // k)][:k]
full = (1 << (1 << C)) - 1

def tbl(mask_bool):
    return int(''.join('1' if b else '0' for b in mask_bool[::-1]), 2)

def pairs_for(m):
    Hrow = H.reshape(1 << C, 1 << C)                 # H[l | m << C] -> Hrow[m, l]
    hL = Hrow[m, :]                                  # h(L, m) for all L
    hR = H[m + (np.arange(1 << C) << C)]             # h(m, R) for all R
    c = p - int(live[m])
    prs = []
    for bb in range(hmax + 1):
        a = bb + c + 1
        if a > hmax:
            continue
        B = tbl(hR <= bb)
        A = full if a <= 0 else tbl(hL >= a)
        if A and B:
            prs.append((B, A))
    return prs

lines = [f"/-! Bitsliced check of the vertical period {p} certificate (bitslice_vper.py). -/",
         "set_option maxRecDepth 100000", "namespace VB",
         f"/-- slots: s = L + 2^{C} R, {1 << (2 * C)} of them -/",
         f"def ones : Nat := (1 <<< (1 <<< {2 * C})) - 1",
         "def var (i : Nat) : Nat := ones / ((1 <<< (1 <<< (i+1))) - 1) * ((1 <<< (1 <<< (i+1))) - (1 <<< (1 <<< i)))",
         "def cst (M i : Nat) : Nat := if (M >>> i) % 2 = 1 then ones else 0",
         f"def rep : Nat := ones / ((1 <<< (1 <<< {C})) - 1)",
         f"def blk : Nat := (1 <<< (1 <<< {C})) - 1",
         f"def mv (k : Nat) : Nat := ones / ((1 <<< ((1 <<< {C}) * (1 <<< (k+1)))) - 1) * ((1 <<< (1 <<< (k+1))) - (1 <<< (1 <<< k)))",
         f"def dstep (x k : Nat) : Nat := let y := x &&& mv k; (x ^^^ y) ||| (y <<< ((1 <<< k) * ((1 <<< {C}) - 1)))",
         "def dil : Nat → Nat → Nat\n  | 0, x => x\n  | k+1, x => dil k (dstep x k)",
         f"def spread (t : Nat) : Nat := dil {C} t * blk",
         "def bad (M : Nat) : Nat :=", *body, f"  {bad}",
         "def viol : List (Nat × Nat) → Nat\n  | [] => 0\n  | (b, a) :: r => (spread b &&& (a * rep)) ||| viol r",
         "def chk (M : Nat) (prs : List (Nat × Nat)) : Bool := Nat.beq ((bad M ^^^ ones) &&& viol prs) 0"]
BATCH = int(__import__('os').environ.get('BATCH', '8'))
nlit = 0
for k0 in range(0, len(ms), BATCH):
    terms = []
    for m in ms[k0:k0 + BATCH]:
        prs = pairs_for(m)
        nlit += 2 * len(prs)
        terms.append(f"chk {m} [" + ", ".join(f"({hex(b)}, {hex(a)})" for b, a in prs) + "]")
    lines.append(f"theorem b{k0} : ({' && '.join(terms)}) = true := by decide +kernel")
lines.append("end VB")
open(out, 'w').write("\n".join(lines) + "\n")
print(f"  wrote {out}: {len(ms)} middle columns, {nlit} table literals, "
      f"{sum(len(x) for x in lines) / 1e6:.1f} MB", flush=True)

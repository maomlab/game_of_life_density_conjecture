"""K.1 (2026-12-10, structure note prop:kappa): an exact LOWER bound on the defect cost kappa_A(c) of a
window class c relative to a certified core A, without an LP.

For each class c:
  1. the depth-4 skeleton of A + c (times the word automaton of WORDS, if set) and its product graph,
     restricted to the edges on cycles;
  2. the core's exact letter table phiD carried over along the joint run (first live partner, as in
     search/strip_group_cert.py);
  3. integer weights w(e) = D chi(e) - phiD(kk, bot) + phiD(k, top), plus t D on the edges that read a
     window of class c.  max cycle mean <= 0 is decided exactly by csrc/cycle_mean.c (relaxation from
     the previous potentials; a positive cycle is a witness);
  4. if t = 0 is feasible, bisection on t in [0, TMAX] (BITS steps): every feasible t is a certified
     lower bound kappa_A(c) >= t, because the carried table is then an eta = 0 certificate for the
     modified excess chi + t [window in c].
Outcomes: 'charged' (lower bound >= KMIN), 'weak' (feasible, bound < KMIN: send to the LP), 'carry
fails' (the carried table has a positive cycle at t = 0: send to the LP; also when no cycle reads c,
since c's windows change the extension pruning), 'capped' (feasible at TMAX: no cycle reads c in a way
that matters), 'no cycle' (no cycle edge reads c and the carried table certifies A + c: eta = 0 there).
usage: [DEPTH=4] [WORDS=...] [TMAX=1] [BITS=14] [KMIN=1e-3] python3 search/strip_kappa_triage.py OUT.jsonl BASE_CLASSES.json BASE_CERT.npz CLASS_HEX [...]"""
import collections
import json
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


def letters_of(codes):
    out = set()
    for code in map(int, codes):
        l, m, r = S.window_letters(code)
        out.add((l << 12) | (m << 6) | r)
    return np.fromiter(out, dtype=np.int64)


def skel(W, depth):
    sk = S.with_words_env(S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down')))
    return sk, S.skeleton_table(sk)


def carry(T, T0, phiD0):
    """Joint run of the new skeleton (table T) and the core's (T0): phi of the first live partner."""
    rel = collections.defaultdict(set)
    seen, stack = {(0, 0)}, [(0, 0)]
    while stack:
        a, b = stack.pop()
        rel[a].add(b)
        for g in range(16):
            na = int(T[a, g])
            if na < 0:
                continue
            nb = int(T0[b, g]) if b >= 0 else -1
            if (na, nb) not in seen:
                seen.add((na, nb))
                stack.append((na, nb))
    phi = np.zeros((T.shape[0], 16), dtype=np.int64)
    unique = 0
    for a, bs in rel.items():
        live = sorted(b for b in bs if b >= 0)
        if live:
            phi[a] = phiD0[live[0]]
        unique += len(live) == 1
    return phi, unique


class Checker:
    """max cycle mean <= 0 for integer weights on a fixed graph, warm-started (csrc/cycle_mean.c)."""

    def __init__(self, n, s, t):
        self.n, self.s, self.t = n, s, t
        self.td = tempfile.TemporaryDirectory()
        self.h = np.zeros(n, dtype=np.int64)

    def feasible(self, w):
        d = self.td.name
        with open(os.path.join(d, 'g.bin'), 'wb') as fh:
            np.array([self.n, len(self.s)], dtype=np.int64).tofile(fh)
            self.s.astype(np.int32).tofile(fh)
            self.t.astype(np.int32).tofile(fh)
            w.astype(np.int64).tofile(fh)
        self.h.tofile(os.path.join(d, 'h0.bin'))
        r = subprocess.run([S._cycle_mean_binary(), os.path.join(d, 'g.bin'), os.path.join(d, 'h.bin'),
                            os.path.join(d, 'h0.bin'), 'feas'], capture_output=True, text=True)
        out = r.stdout.split()
        if not out or out[0] == 'acyclic':
            return True, None
        ok = out[2] == 'certified'
        if ok:
            self.h = np.fromfile(os.path.join(d, 'h.bin'), dtype=np.uint8)[:8 * self.n].view(np.int64).copy()
        return ok, (int(out[0]), int(out[1]))


def triage(c, base, T0, phiD0, D, depth, tmax, bits, kmin):
    t0 = time.time()
    adm = np.flatnonzero(pairwin.admissible_table())
    W = np.intersect1d(pairwin.class_members(base + [c]), adm)
    Wc = np.intersect1d(pairwin.class_members([c]), adm)
    sk, T = skel(W, depth)
    phi, unique = carry(T, T0, phiD0)
    PA = S.build_product_arrays(W, sk)
    n = PA.nverts
    st = np.flatnonzero(PA.kind == 0)
    s0, d0 = PA.src[st], PA.dst[st]
    _, lab = connected_components(sp.csr_matrix((np.ones(len(st)), (s0, d0)), shape=(n, n)), directed=True, connection='strong')
    sz = np.bincount(lab)
    st = st[(lab[s0] == lab[d0]) & ((sz[lab[s0]] > 1) | (s0 == d0))]
    TOP, BOT = S._topbot()
    src, dst, cc, k, kk, chi = PA.src[st], PA.dst[st], PA.c[st], PA.k[st], PA.kk[st], PA.chi[st]
    trip = (PA.va[src].astype(np.int64) << 12) | (PA.vb[src].astype(np.int64) << 6) | cc.astype(np.int64)
    inc = (chi != 127) & np.isin(trip, letters_of(Wc))
    w = np.where(chi != 127, chi.astype(np.int64) * D, 0) - phi[kk, BOT[cc]] + phi[k, TOP[cc]]
    rec = {'class': f'0x{c:05x}', 'nbase': len(base), 'depth': depth, 'words': os.environ.get('WORDS', ''),
           'K': int(sk.K), 'unique_partner': int(unique), 'cycle_edges': int(len(st)), 'cycle_edges_c': int(inc.sum())}
    chk = Checker(n, src, dst)
    ok, wit = chk.feasible(w)
    if not inc.any() and ok:           # c on no cycle, and the carried table certifies A + c as is
        rec.update(outcome='no cycle', carry_ok=True, seconds=round(time.time() - t0))
        return rec
    if not inc.any():
        # (2026-12-11) c on no cycle is NOT enough: c's windows change which row pairs extend by
        # `depth` rows, and that can open positive cycles among the core's windows (0x0db6d against the
        # 69 classes: no cycle reads it, yet 69 + 0db6d has a fake at depth 4).  To the LP.
        rec.update(outcome='carry fails', no_cycle_c=True, carried_eta=str(Fraction(wit[0], wit[1] * D)),
                   seconds=round(time.time() - t0))
        return rec
    if not ok:
        rec.update(outcome='carry fails', carried_eta=str(Fraction(wit[0], wit[1] * D)), seconds=round(time.time() - t0))
        return rec
    # bisection on t (in units of 1/2^bits of tmax): largest feasible
    lo, hi = 0, 1 << bits                          # t = tmax * x / 2^bits; lo feasible
    step_D = lambda x: int(Fraction(tmax) * x * D / (1 << bits))   # noqa: E731
    if chk.feasible(w + step_D(hi) * inc)[0]:
        rec.update(outcome='capped', kappa_lb=tmax, seconds=round(time.time() - t0))
        return rec
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if chk.feasible(w + step_D(mid) * inc)[0]:
            lo = mid
        else:
            hi = mid
    lb = step_D(lo) / D
    rec.update(outcome='charged' if lb >= kmin else 'weak', kappa_lb=lb, kappa_ub_grid=step_D(hi) / D,
               seconds=round(time.time() - t0))
    return rec


def main(out, base_json, base_cert, *classes):
    depth = int(os.environ.get('DEPTH', '4'))
    tmax = Fraction(os.environ.get('TMAX', '1'))
    bits = int(os.environ.get('BITS', '14'))
    kmin = float(os.environ.get('KMIN', '1e-3'))
    base = [int(r) for r in json.load(open(base_json))]
    z = np.load(base_cert)
    phiD0, D = z['phiD'].astype(np.int64), int(z['D'])
    adm = np.flatnonzero(pairwin.admissible_table())
    W0 = np.intersect1d(pairwin.class_members(base), adm)
    sk0 = S.with_words_env(S.product_skeleton(S.extension_skeleton(W0, depth, 'up'), S.extension_skeleton(W0, depth, 'down')))
    T0 = S.skeleton_table(sk0)
    assert T0.shape[0] == phiD0.shape[0], 'base certificate does not match the base skeleton'
    done = set()
    if os.path.exists(out):
        done = {json.loads(ln)['class'] for ln in open(out) if ln.strip()}
    for x in classes:
        c = int(x, 16)
        if f'0x{c:05x}' in done or c in base:
            continue
        rec = triage(c, base, T0, phiD0, D, depth, tmax, bits, kmin)
        print(json.dumps(rec), flush=True)
        with open(out, 'a') as f:
            f.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main(*sys.argv[1:])

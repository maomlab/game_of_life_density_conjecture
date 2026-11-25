"""Exact (rational) certificates for the coupled thin LP.

Floating-point solvers return approximate certificates.  Three routines turn them into statements
with no rounding in them:

* :func:`verify_exact`: check an integer certificate (all potentials over a common denominator)
  on *every* word of the sector, in integer arithmetic.  This is the trust anchor on the Python
  side; the Lean checker ``ThinCoupled`` checks the same inequality in the kernel.
* :func:`bellman_ford_certificate`: fix h_V and z on a grid 1/Q; then an exact h_H exists iff the
  graph on horizontal keys with an edge right(w) -> left(w) of weight
  omega(w) = val(w) - c + (vertical and rotation terms) has no positive cycle, and h_H is the
  longest-path potential (integer Bellman-Ford).  Gives an exact bound slightly above the LP value;
  it cannot reach a value at which genuine configurations are tight unless h_V and z are exact.
* :func:`vertex_certificate`: the exact rational vertex of the LP from an optimal basis (the square
  integer system on the tight rows), by mixed-precision iterative refinement and continued
  fractions.  Gives the exact LP value (for example 39/77 at 3x6, 1/2 on restricted class sets at
  3x11) when the basis matrix is well conditioned.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import os
from math import lcm
from pathlib import Path

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

from . import words as W
from .lp import ThinLP

try:  # numba makes the Gauss-Seidel Bellman-Ford fast; the fallback is plain Python
    import numba

    _njit = numba.njit(cache=True)
except Exception:  # pragma: no cover
    numba = None

    def _njit(f):
        return f


def code_index(sorted_codes: np.ndarray, codes: np.ndarray) -> np.ndarray:
    """Index of each packed code (n, L) in a sorted table (m, L) (as produced by np.unique(axis=0)).

    Raises if a code is missing.
    """
    L = sorted_codes.shape[1]
    if L == 1:
        idx = np.searchsorted(sorted_codes[:, 0], codes[:, 0])
        idx = np.minimum(idx, len(sorted_codes) - 1)
        if not (sorted_codes[idx, 0] == codes[:, 0]).all():
            raise KeyError("a key of a word is not in the certificate's key table")
        return idx
    dt = np.dtype([(f"f{i}", sorted_codes.dtype) for i in range(L)])
    tab = np.ascontiguousarray(sorted_codes).view(dt).ravel()
    q = np.ascontiguousarray(codes).view(dt).ravel()
    idx = np.minimum(np.searchsorted(tab, q), len(tab) - 1)
    if not (tab[idx] == q).all():
        raise KeyError("a key of a word is not in the certificate's key table")
    return idx


def _word_chunks(T, width, k, max_limited, chunk=1 << 21):
    allw, n = W.enumerate_words(T, width, k, max_limited, reps_only=False)
    for a in range(0, n, chunk):
        yield allw[a:a + chunk]


def _terms(x, lp: ThinLP):
    """Signed key indices and square-orbit indices of a chunk of words (any words of the sector)."""
    width, k = lp.width, lp.k
    lmask = (1 << (width - 1)) - 1
    xi = x.astype(np.int64)
    left = (xi & lmask) | ((xi >> width) & lmask) << (width - 1)
    right = ((xi >> 1) & lmask) | ((xi >> (width + 1)) & lmask) << (width - 1)
    b0, a0 = (k - lp.hkey) // 2, (k - 1 - lp.vkey) // 2
    cl, sl = W.canon_keys(left[:, b0:b0 + lp.hkey], width - 1, 0)
    cr, sr = W.canon_keys(right[:, b0:b0 + lp.hkey], width - 1, 0)
    ct, st = W.canon_keys(xi[:, 1 + a0:1 + a0 + lp.vkey], width, 2)
    cb, sb = W.canon_keys(xi[:, a0:a0 + lp.vkey], width, 2)
    out = dict(il=code_index(lp.oH, cl), ir=code_index(lp.oH, cr), sl=sl, sr=sr,
               it=code_index(lp.oV, ct), ib=code_index(lp.oV, cb), st=st, sb=sb,
               left=left, right=right)
    if lp.rot:
        zp, zn = [], []
        for j in range(k - width + 1):
            sq = xi[:, j:j + width]
            zp.append(code_index(lp.orbs, W.square_orbit(sq, width)))
            zn.append(code_index(lp.orbs, W.square_orbit(W.square_rot_inv(sq, width), width)))
        out["zp"], out["zn"] = np.stack(zp, axis=1), np.stack(zn, axis=1)
    return out


def _val_units(x, width, k):
    """Density of the middle row(s) in units of 1/(4 width): an integer array."""
    pc = np.array([bin(v).count("1") for v in range(1 << (2 * width))], dtype=np.int64)
    if k % 2:
        return 2 * pc[x[:, k // 2]]
    return pc[x[:, k // 2 - 1]] + pc[x[:, k // 2]]


@dataclass
class ExactCertificate:
    """Integer certificate: potentials ``y`` (c, h_H, h_V, z; object or int64 array) over the common
    denominator ``den``; the bound is ``c = y[0] / den``."""

    y: np.ndarray
    den: int

    @property
    def c(self) -> Fraction:
        return Fraction(int(self.y[0]), int(self.den))


def to_integer_certificate(yq) -> ExactCertificate:
    """Common denominator for a list of Fractions."""
    den = lcm(*[q.denominator for q in yq])
    y = np.array([int(q * den) for q in yq], dtype=object)
    if max(abs(int(v)) for v in y) < 2 ** 40 and den < 2 ** 40:
        y = y.astype(np.int64)
    return ExactCertificate(y, int(den))


def verify_exact(lp: ThinLP, T: np.ndarray, cert: ExactCertificate, max_limited: int | None = None):
    """Check the certificate on every word of the sector, exactly.

    Returns ``(worst, n_words)``: the largest value over all words of
    ``4 width den (val - c + transfers)`` (an integer; the certificate is valid iff it is <= 0) and
    the number of words checked.  ``lp`` supplies the key tables; ``T`` the sector's row triples.
    """
    width, k = lp.width, lp.k
    unit = 4 * width
    y = cert.y
    big = y.dtype == object
    nH, nV = lp.nH, lp.nV
    hH, hV, Z = y[1:1 + nH] * unit, y[1 + nH:1 + nH + nV] * unit, y[1 + nH + nV:] * unit
    c_units = int(y[0]) * unit
    worst, n = None, 0
    for x in _word_chunks(T, width, k, max_limited):
        t = _terms(x, lp)
        v = _val_units(x, width, k)
        if big:
            v = v.astype(object) * cert.den
            s = {key: t[key].astype(object) for key in ("sl", "sr", "st", "sb")}
        else:
            v = v * cert.den
            s = t
        lhs = v - c_units + s["sr"] * hH[t["ir"]] - s["sl"] * hH[t["il"]] \
            + s["st"] * hV[t["it"]] - s["sb"] * hV[t["ib"]]
        if lp.rot:
            for j in range(t["zp"].shape[1]):
                lhs = lhs + Z[t["zp"][:, j]] - Z[t["zn"][:, j]]
        m = int(max(lhs)) if big else int(lhs.max())
        worst = m if worst is None else max(worst, m)
        n += len(x)
    return worst, n


# ---------------------------------------------------------------------------------------------
# Bellman-Ford on the horizontal key graph
# ---------------------------------------------------------------------------------------------

@_njit
def _bellman_ford(src, dst, w, g, maxpass):
    """Longest-path relaxation g[dst] >= g[src] + w in place (Gauss-Seidel sweeps).  Returns the
    number of passes (maxpass + 1 if still changing) and the predecessor edge of each node."""
    n = g.shape[0]
    pred = np.full(n, -1, dtype=np.int64)
    for p in range(maxpass):
        changed = False
        for e in range(src.shape[0]):
            v = g[src[e]] + w[e]
            if v > g[dst[e]]:
                g[dst[e]] = v
                pred[dst[e]] = e
                changed = True
        if not changed:
            return p + 1, pred
    return maxpass + 1, pred


def _find_cycle(pred, src, n):
    """A cycle in the predecessor graph, as a list of edge indices (None if there is none)."""
    seen = np.full(n, -1, dtype=np.int64)
    for start in range(n):
        if pred[start] < 0 or seen[start] >= 0:
            continue
        v = start
        while v >= 0 and seen[v] < 0:
            seen[v] = start
            e = pred[v]
            if e < 0:
                break
            v = src[e]
        if v >= 0 and seen[v] == start and pred[v] >= 0:
            cyc, u = [], v
            while True:
                e = pred[u]
                cyc.append(int(e))
                u = src[e]
                if u == v:
                    return cyc
    return None


@dataclass
class BFResult:
    c: Fraction                 #: the target actually used (rounded up to the grid)
    valid: bool                 #: True: an exact certificate at c exists with these h_V, z
    passes: int
    cycle_len: int = 0          #: when not valid: a positive cycle of this many words ...
    cycle_excess: Fraction = Fraction(0)   #: ... with this total excess
    cert: ExactCertificate | None = None


def bellman_ford_certificate(lp: ThinLP, T: np.ndarray, y: np.ndarray, target: Fraction, Q: int = 1 << 24,
                             max_limited: int | None = None, maxpass: int = 4000) -> BFResult:
    """Exact certificate at ``target`` from an approximate one, keeping h_V and z rounded to 1/Q.

    Works on all words (no symmetry reduction: the rounded h_V and z are still odd / even under the
    shape group because they are indexed by orbits, but h_H is recomputed per actual key).  The
    returned certificate has its h_H indexed by actual keys, so it is reported through ``valid`` and
    ``c`` only; use :func:`vertex_certificate` for a certificate in the LP's own variables.
    """
    width, k = lp.width, lp.k
    assert lp.hkey == k and lp.vkey == k - 1, "reduced keys are not supported here"
    c0, hH, hV, z = lp.split(np.asarray(y, dtype=float))
    HV = np.round(hV * Q).astype(np.int64)
    Z = np.round(z * Q).astype(np.int64) if lp.rot else None
    S = 4 * width * Q                                   # all weights are multiples of 1/S
    Lc, Rc, om, gL, gR = [], [], [], [], []
    for x in _word_chunks(T, width, k, max_limited):
        t = _terms(x, lp)
        f = t["st"] * HV[t["it"]] - t["sb"] * HV[t["ib"]]
        if lp.rot:
            f = f + Z[t["zp"]].sum(axis=1) - Z[t["zn"]].sum(axis=1)
        om.append(_val_units(x, width, k) * Q + 4 * width * f)
        Lc.append(W.pack(t["left"], 2 * (width - 1)))
        Rc.append(W.pack(t["right"], 2 * (width - 1)))
        gL.append(t["sl"] * hH[t["il"]])
        gR.append(t["sr"] * hH[t["ir"]])
    om = np.concatenate(om)
    N = len(om)
    keys, inv = np.unique(np.concatenate(Lc + Rc), axis=0, return_inverse=True)
    inv = inv.ravel()
    Li, Ri = inv[:N].astype(np.int64), inv[N:].astype(np.int64)
    n = len(keys)
    g0 = np.full(n, -np.inf)
    np.maximum.at(g0, Li, np.concatenate(gL))
    np.maximum.at(g0, Ri, np.concatenate(gR))
    num = -((-target.numerator * S) // target.denominator)      # round the target up to the grid
    c = Fraction(num, S)
    w = om - num
    g = np.floor(g0 * S).astype(np.int64)
    passes, pred = _bellman_ford(Ri, Li, w, g, maxpass)
    if passes <= maxpass:
        return BFResult(c, True, int(passes))
    cyc = _find_cycle(pred, Ri, n)
    if cyc:
        return BFResult(c, False, int(passes), len(cyc), Fraction(int(w[cyc].sum()), S))
    return BFResult(c, False, int(passes))


# ---------------------------------------------------------------------------------------------
# Exact vertex from an optimal basis
# ---------------------------------------------------------------------------------------------

def _int_matvec(Bcsr, X):
    """Exact product of an integer sparse matrix with an object vector of Python ints."""
    out = np.zeros(Bcsr.shape[0], dtype=object)
    coo = Bcsr.tocoo()
    for v in np.unique(coo.data):
        m = coo.data == v
        np.add.at(out, coo.row[m], X[coo.col[m]] * int(v))
    return out


@dataclass
class VertexResult:
    ok: bool                         #: B x = b reproduced exactly
    value: Fraction | None
    yq: list | None                  #: the certificate as Fractions (nonbasic variables are 0)
    rounds: int
    residual_bits: list
    max_denominator: int = 0
    message: str = ""
    interrupted: bool = False        #: stopped for the job's deadline; the state file resumes it


def _common_denominator_solution(X, E, den_b, bound):
    """Rational x with x_i ~ X_i / (den_b 2^E), all over one denominator D <= bound, or None.

    The components of a vertex share a denominator (a divisor of det B), so after the first
    continued-fraction reconstruction most components are already integers times 1/D; only the
    others need their own reconstruction, which multiplies D by a new factor.  Returns the
    numerators n (object array) and D with x = n / D."""
    S = den_b << E
    half = S >> 1
    tol = 1 << max(E // 2, 1)                  # |D X_i - n_i S| far below S: an exact multiple of 1/D
    D = 1
    n = np.empty(len(X), dtype=object)
    for i, v in enumerate(X):
        v = int(v)
        t = v * D
        q, r = divmod(t + half, S)
        r -= half
        if abs(r) > tol * D:
            f = Fraction(t, S).limit_denominator(max(bound // D, 1))
            if f.denominator > 1:
                D *= f.denominator
                if D > bound:
                    return None
                n[:i] *= f.denominator
                t = v * D
                q, r = divmod(t + half, S)
        n[i] = q
    return n, D


def vertex_certificate(lp: ThinLP, col_status: np.ndarray, row_status: np.ndarray, rounds: int = 4000,
                       A=None, log=None, max_bits: int = 1 << 18, state_file=None, time_left=None,
                       checkpoint_every: float = 1800.0) -> VertexResult:
    """Exact rational vertex of the LP from a simplex basis (HiGHS statuses, e.g. from
    ``solve_highs(lp, crossover=True)``).

    All columns are free and nonbasic columns sit at 0, so the basic variables solve the square
    integer system B x_B = b on the nonbasic (tight) rows.  x is kept as integers over 12 * 2^E.
    Each round computes the residual exactly and solves for a correction with a float LU of B.
    The step (bits added to E per round) adapts to what the LU delivers: a round with step s
    multiplies the residual by about 2^s * eps * cond(B), so the next step is set from the
    measured factor, a few bits below the break-even point (a fixed 40-bit step diverged on the A3
    bases, whose condition number is about 2^21).

    Reconstruction is tried when E passes 256, 512, ..., 4096 bits and then every 2048 bits: the
    components are rebuilt over one common denominator (continued fractions only where a new
    factor appears) and B x = b is checked in integers.  The denominators grow fast with the height
    (205 digits at A3 3x8, more than 1200 at 3x9), so tall bases need many thousand bits.

    ``state_file``: the refinement state is saved there every ``checkpoint_every`` seconds and when
    ``time_left()`` (seconds, or None) drops to zero; a later call with the same basis resumes from
    it (``interrupted`` is then set on the result).  Fails (ok = False) when the residual does not
    shrink or no reconstruction verifies within ``max_bits``.
    """
    import pickle
    import time

    import highspy

    BASIC = int(highspy.HighsBasisStatus.kBasic)
    A = lp.matrix() if A is None else A
    bcols = np.flatnonzero(col_status == BASIC)
    trows = np.flatnonzero(row_status != BASIC)
    if len(bcols) != len(trows):
        return VertexResult(False, None, None, 0, [], message="basis is not square")
    B = A.tocsr()[trows][:, bcols].tocsc()
    assert np.all(B.data == np.round(B.data))
    B = sp.csc_matrix((B.data.astype(np.int64), B.indices, B.indptr), shape=B.shape)
    den_b = 4 * lp.width                                  # val is a multiple of 1/(4 width)
    bint = np.array([int(round(-v * den_b)) for v in lp.val[trows]], dtype=object)
    lu = spla.splu(B.astype(float).tocsc())
    Bcsr = B.tocsr()

    def reconstruct(X, E):
        sol = _common_denominator_solution(X, E, den_b, 1 << max(E // 2 - 10, 20))
        if sol is None:
            return None
        n, D = sol
        if any(int(v) != 0 for v in _int_matvec(Bcsr, n) * den_b - bint * D):
            return None
        return [Fraction(int(v), D) for v in n]

    fingerprint = (len(bcols), int(bcols[:64].sum()), int(trows[:64].sum()), int(bint[:64].sum()))
    E, step, next_try = 0, 20, 256
    X = np.zeros(len(bcols), dtype=object)                # x = X / (den_b 2^E)
    bits, xq, prev = [], None, None
    if state_file is not None and Path(state_file).exists():
        st = pickle.load(open(state_file, "rb"))
        if st.get("fingerprint") == fingerprint:
            E, step, next_try, X, bits, prev = st["E"], st["step"], st["next_try"], st["X"], st["bits"], st["prev"]
            if log:
                log(f"  refinement resumed from {Path(state_file).name} at scale 2^{E} (round {len(bits)})")
        elif log:
            log(f"  {Path(state_file).name} is for another basis; ignored")

    def save_state():
        if state_file is None:
            return
        tmp = Path(str(state_file) + ".tmp")
        with open(tmp, "wb") as f:
            pickle.dump({"fingerprint": fingerprint, "E": E, "step": step, "next_try": next_try, "X": X,
                         "bits": bits, "prev": prev}, f, protocol=pickle.HIGHEST_PROTOCOL)
        os.replace(tmp, state_file)
        if log:
            log(f"  refinement state saved at scale 2^{E}")

    last_save = time.time()
    for r in range(len(bits), rounds):
        if time_left is not None and (tl := time_left()) is not None and tl <= 0:
            save_state()
            return VertexResult(False, None, None, len(bits), bits, interrupted=True,
                                message=f"stopped for the job's deadline at scale 2^{E}; resubmit to continue")
        if state_file is not None and time.time() - last_save > checkpoint_every:
            save_state()
            last_save = time.time()
        res = bint * (1 << E) - _int_matvec(Bcsr, X)
        rmax = max(abs(int(v)) for v in res)
        bits.append(rmax.bit_length())
        if log:
            log(f"  refinement round {r}: residual 2^{rmax.bit_length()} at scale 2^{E} (step {step})")
        if rmax == 0:
            xq = [Fraction(int(v), den_b << E) for v in X]
            break
        if prev is not None:
            # factor achieved by the last step: residual_new ~ residual_old * 2^(step_old) * delta
            gain = prev[1] - (rmax.bit_length() - prev[0])     # bits of accuracy the LU delivered
            if rmax.bit_length() <= 8:                         # at the rounding floor: the LU is better
                step = min(50, step + 8)                       # than the step, so take larger steps
            elif gain < 2 and step <= 2:
                return VertexResult(False, None, None, len(bits), bits,
                                    message="the refinement does not converge (LU too inaccurate)")
            else:
                step = int(min(50, max(1, gain - 3)))
        if E >= next_try:
            t0 = time.time()
            xq = reconstruct(X, E)
            if log:
                log(f"  reconstruction at 2^{E}: {'verified' if xq is not None else 'not yet'} "
                    f"({time.time() - t0:.0f}s)")
            if xq is not None:
                break
            next_try = next_try * 2 if next_try < 4096 else next_try + 2048
            if next_try > max_bits:
                break
        scale = max(rmax.bit_length() - 50, 0)
        rf = np.array([float(int(v) >> scale) if scale else float(v) for v in res])
        d = lu.solve(rf)
        X = X * (1 << step) + np.array([int(round(v * (1 << step))) for v in d], dtype=object) * (1 << scale)
        prev = (rmax.bit_length(), step)
        E += step
    if xq is None:
        return VertexResult(False, None, None, len(bits), bits,
                            message=f"no exact solution of B x = b reconstructed (precision 2^{E})")
    full = [Fraction(0)] * lp.nv
    for j, q in zip(bcols, xq):
        full[j] = q
    return VertexResult(True, full[0], full, len(bits), bits, max(q.denominator for q in xq))

"""Solving the coupled thin LP, and reading its solutions.

Backends:

* HiGHS (``ipm``, ``pdlp``, ``simplex``) on the CPU, through ``highspy``;
* the package's own restarted PDHG (:mod:`gol_density.pdhg`) on CPU or GPU (``pdhg``).

Whatever the backend, :meth:`ThinLP.certificate_bound` turns the returned certificate into a valid
upper bound (value + largest violation over all rows); solver tolerances never enter a claim.
"""
from __future__ import annotations

import time
from dataclasses import dataclass, field

import numpy as np

from .. import allowed as allowed_mod
from .. import pairwin
from . import words as W
from .lp import ThinLP


@dataclass
class Solution:
    value: float                 #: objective reported by the solver
    y: np.ndarray                #: certificate (c, h_H, h_V, z)
    mu: np.ndarray | None        #: pseudo-measure on the orbit rows (sums to 1), if available
    status: str
    seconds: float
    bound: float | None = None   #: verified bound of the certificate over all rows
    max_violation: float | None = None
    info: dict = field(default_factory=dict)


def solve_highs(lp: ThinLP, solver: str = "ipm", crossover: bool = False, tol: float | None = None,
                log_file: str | None = None, threads: int | None = None, time_limit: float | None = None,
                A=None) -> Solution:
    """Solve with HiGHS.  ``solver``: 'ipm', 'pdlp', 'simplex' or 'choose'."""
    import highspy

    t0 = time.time()
    A = lp.matrix() if A is None else A
    N, nv = A.shape
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", solver)
    h.setOptionValue("run_crossover", "on" if crossover else "off")
    h.setOptionValue("ipm_optimality_tolerance", 1e-10 if tol is None else tol)
    if tol is not None and solver == "pdlp":
        h.setOptionValue("pdlp_d_gap_tol", tol)
    if threads:
        h.setOptionValue("threads", int(threads))
    if time_limit:
        h.setOptionValue("time_limit", float(time_limit))
    if log_file:
        h.setOptionValue("output_flag", True)
        h.setOptionValue("log_to_console", False)
        h.setOptionValue("log_file", log_file)
    inf = highspy.kHighsInf
    L = highspy.HighsLp()
    L.num_col_, L.num_row_ = nv, N
    cost = np.zeros(nv)
    cost[0] = 1
    L.col_cost_, L.col_lower_, L.col_upper_ = cost, np.full(nv, -inf), np.full(nv, inf)
    L.row_lower_, L.row_upper_ = np.full(N, -inf), -lp.val
    L.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    L.a_matrix_.start_ = A.indptr.astype(np.int32)
    L.a_matrix_.index_ = A.indices.astype(np.int32)
    L.a_matrix_.value_ = A.data
    h.passModel(L)
    h.run()
    sol = h.getSolution()
    y = np.array(sol.col_value)
    mu = np.maximum(-np.array(sol.row_dual), 0)
    if mu.sum() > 0:
        mu = mu / mu.sum()
    info = {}
    if crossover:
        b = h.getBasis()
        info["col_status"] = np.array([int(s) for s in b.col_status])
        info["row_status"] = np.array([int(s) for s in b.row_status])
    out = Solution(float(y[0]), y, mu, h.modelStatusToString(h.getModelStatus()), time.time() - t0,
                   info=info)
    out.bound, out.max_violation = lp.certificate_bound(y)
    return out


def solve(lp: ThinLP, solver: str = "ipm", **kw) -> Solution:
    """Dispatch on the backend name: 'ipm', 'pdlp', 'simplex' (HiGHS) or 'pdhg' (own, CPU/GPU)."""
    if solver == "pdhg":
        from .. import pdhg
        return pdhg.solve_thin(lp, **kw)
    return solve_highs(lp, solver=solver, **kw)


def class_mass(lp: ThinLP, mu: np.ndarray, threshold: float = 1e-12) -> dict[int, float]:
    """Frequency of every 3x3 window class in a pseudo-measure (width 3 only).

    The frequency of a class is the mass of the words containing it, averaged over the k - 2
    vertical positions of the window.  Orbit rows stand for their whole orbit, and classes are
    invariant under the shape group, so the representatives suffice.
    """
    assert lp.width == 3
    canon = pairwin.canon_table()
    codes = W.word_window_codes(lp.x, 3)[:, :, 0]
    live = mu > threshold
    out: dict[int, float] = {}
    cls = canon[codes[live]]
    wts = np.repeat(mu[live][:, None], lp.k - 2, axis=1) / (lp.k - 2)
    u, inv = np.unique(cls, return_inverse=True)
    tot = np.bincount(inv.ravel(), weights=wts.ravel(), minlength=len(u))
    for c, m in zip(u, tot):
        out[int(c)] = float(m)
    return out


def glue_report(lp: ThinLP, mu: np.ndarray, allowed_name: str = "A2", extra_classes=()) -> dict:
    """Classes of the optimum outside an allowed set: {'frequency', 'classes': [(code, mass)]}."""
    mass = class_mass(lp, mu)
    ok = allowed_mod.allowed_table(allowed_name, extra_classes)
    glue = sorted(((c, m) for c, m in mass.items() if not ok[c]), key=lambda t: -t[1])
    return {"allowed": allowed_name, "frequency": float(sum(m for _, m in glue)),
            "classes": [(f"{c:#07x}", m) for c, m in glue],
            "support_classes": sorted(f"{c:#07x}" for c in mass)}

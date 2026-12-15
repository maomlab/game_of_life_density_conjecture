"""The coupling basis of search/strip_cpl.py (2026-12-14): every c = U u sums to zero on each D4 orbit, is
constant under generation swap and vertical flip, and has the full dimension (sub-orbits - orbits)."""
import json
import os
import sys

import numpy as np

ROOT = os.path.join(os.path.dirname(__file__), "..")
sys.path.insert(0, os.path.join(ROOT, "search"))


def test_coupling_basis_S69():
    import strip_cpl
    from gol_density import pairwin

    classes = [int(r) for r in json.load(open(os.path.join(ROOT, "hpc/units/data/S69_classes.json")))]
    W = np.intersect1d(pairwin.class_members(classes), np.flatnonzero(pairwin.admissible_table()))
    CB = strip_cpl.coupling_basis(W)
    assert CB["n_orbits"] == 69
    assert CB["nu"] == CB["n_sub"] - CB["n_orbits"]
    U = CB["U"]
    assert set(np.unique(U.data).tolist()) <= {-4, -2, -1, 1}
    u = np.random.default_rng(0).integers(-9, 10, CB["nu"])
    c = U @ u
    assert strip_cpl.check_zero_orbit_sums(W, c)
    _, _, vfl, sw = strip_cpl._tables()
    pos = lambda img: np.searchsorted(W, img)   # noqa: E731
    assert (c[pos(sw[W])] == c).all() and (c[pos(vfl[W])] == c).all()
    bad = c.copy()
    bad[0] += 1
    assert not strip_cpl.check_zero_orbit_sums(W, bad)
    # rows_of reproduces U rows, with zero rows for -1
    R = strip_cpl.rows_of(U, np.array([3, -1, 0, 3]))
    assert (R[0].toarray() == U[3].toarray()).all() and R[1].nnz == 0 and (R[2].toarray() == U[0].toarray()).all()

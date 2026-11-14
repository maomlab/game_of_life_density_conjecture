"""Witness oscillators: explicit period-2 configurations of density exactly 1/2.

Each allowed set was enlarged because of one of these (``data/witnesses.json``).  They are the
evidence that the listed window classes are *genuine* (occur at density 1/2) and are re-checked from
scratch by :func:`check`: Life in both directions, density, and the window classes outside each
allowed set.

Two kinds:

* ``torus``: both generations as lists of 0/1 strings (rows), periodic in both directions;
* ``family``: a configuration invariant under the translation (a, b), given by two words of period
  L; the cell in column i, row j has the value ``word[(b i - a j) mod L]``.
"""
from __future__ import annotations

import json
from importlib import resources

import numpy as np

from . import allowed, life, pairwin


def load() -> dict:
    return json.loads(resources.files("gol_density").joinpath("data", "witnesses.json").read_text())


def arrays(w: dict) -> tuple[np.ndarray, np.ndarray, int]:
    """Both generations on a torus, and the number of cells in one period of the configuration."""
    if w["kind"] == "torus":
        A = np.array([[int(c) for c in row] for row in w["rows"]])
        B = np.array([[int(c) for c in row] for row in w["rows_b"]])
        return A, B, A.size
    wa = [int(c) for c in w["word_a"]]
    wb = [int(c) for c in w["word_b"]]
    A, B, _ = life.lattice_configuration(wa, wb, w["a"], w["b"])
    return A, B, len(wa)


def check(w: dict) -> dict:
    """Re-check a witness from scratch."""
    A, B, cells = arrays(w)
    codes = np.unique(np.concatenate([pairwin.window_codes(A, B).ravel(), pairwin.window_codes(B, A).ravel()]))
    canon = pairwin.canon_table()
    adm = pairwin.admissible_table()
    rep = {"period2": life.is_period2(A, B), "density": str(life.density(A, B)), "cells": cells,
           "all_admissible": bool(adm[codes].all()), "outside": {}}
    for name in allowed.NAMES:
        ok = allowed.allowed_table(name)
        rep["outside"][name] = sorted({f"{int(c):#07x}" for c in canon[codes[~ok[codes]]]})
    rep["ok"] = rep["period2"] and rep["density"] == "1/2" and rep["all_admissible"]
    return rep


def check_all() -> dict:
    return {name: check(w) for name, w in load().items()}

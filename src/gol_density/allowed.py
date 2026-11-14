"""Allowed sets of 3x3 pair windows.

An *allowed set* is a set of pair-window codes meant to contain every window of the period-2
configurations of density exactly 1/2 that are known so far.  Windows outside it are called *glue*
(relative to that set).  The sets are nested and each was enlarged when a search found a
density-1/2 oscillator with windows outside the previous set:

========  =======  =======  ==========================================================================
name      windows  classes  how it was obtained
========  =======  =======  ==========================================================================
``base``    1 191      122  static + complementary windows + density-1/2 orbits on tori <= 32 cells,
                            closed under the kappa* minimizers of small families (2026-11-04)
``A1``      1 601      153  + 31 classes on density-1/2 cycles of vertical period 8 (2026-11-04)
``A2``      1 681      158  + 5 classes of the period-176 oscillator of family (7,4) (2026-11-05)
``A3``      1 713      161  + 3 classes (0x015aa, 0x0391c, 0x08af5) on density-1/2 cycles of
                            family (10,1) (found 2026-11-05, recognized 2026-11-14)
========  =======  =======  ==========================================================================

No set is known to be complete.  Every closure test so far that reached a new scale (vertical period
8, families with |a| + |b| = 11) found new classes; see ``ROADMAP.md``.

All sets are closed under the 16 symmetries (square symmetries and exchange of the generations).
"""
from __future__ import annotations

from functools import lru_cache
from importlib import resources

import numpy as np

from . import pairwin

NAMES = ("base", "A1", "A2", "A3")
_FILES = {
    "base": ["allowed_base.txt"],
    "A1": ["allowed_base.txt", "allowed_A1_extra.txt"],
    "A2": ["allowed_base.txt", "allowed_A1_extra.txt", "allowed_A2_extra.txt"],
    "A3": ["allowed_base.txt", "allowed_A1_extra.txt", "allowed_A2_extra.txt", "allowed_A3_extra.txt"],
}


def _read_codes(fname: str) -> np.ndarray:
    text = resources.files("gol_density").joinpath("data", fname).read_text()
    out = []
    for line in text.splitlines():
        line = line.split("#")[0].strip()
        if line:
            out.extend(int(tok, 16) for tok in line.split())
    return np.array(out, dtype=np.int64)


@lru_cache(maxsize=None)
def _named(name: str) -> np.ndarray:
    if name not in _FILES:
        raise KeyError(f"unknown allowed set {name!r}; known: {', '.join(NAMES)}")
    ok = np.zeros(pairwin.NCODES, dtype=bool)
    for fname in _FILES[name]:
        ok[_read_codes(fname)] = True
    ok.setflags(write=False)
    return ok


def allowed_table(name: str = "A2", extra_classes=()) -> np.ndarray:
    """Boolean table over the 2^18 codes for a named allowed set, optionally enlarged by whole
    classes (any member code names its class).  Only admissible codes are ever marked."""
    ok = _named(name).copy()
    if len(extra_classes):
        ok[pairwin.class_members(extra_classes)] = True
        ok &= pairwin.admissible_table()
    return ok


def glue_classes(name: str = "A2") -> np.ndarray:
    """Class representatives of the admissible windows outside the named allowed set."""
    return pairwin.classes(pairwin.admissible_table() & ~_named(name))


def parse_classes(spec) -> list[int]:
    """Class list from a comma-separated string of hex codes, or an iterable of ints."""
    if spec is None or spec == "":
        return []
    if isinstance(spec, str):
        return [int(tok, 16) for tok in spec.replace(" ", "").split(",") if tok]
    return [int(v) for v in spec]

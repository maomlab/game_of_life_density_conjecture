"""The Life rule on tori, and elementary facts about period-2 configurations.

Arrays are 0/1 integer arrays indexed [row, column] with periodic boundary conditions.  A *sheared*
torus (lattice spanned by (W, 0) and (s, H)) is handled by :func:`step_lattice`.
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np


def neighbours(x: np.ndarray) -> np.ndarray:
    """Number of live cells among the 8 neighbours, on the torus."""
    x = np.asarray(x, dtype=np.int64)
    n = np.zeros_like(x)
    for dr in (-1, 0, 1):
        for dc in (-1, 0, 1):
            if dr or dc:
                n += np.roll(x, (dr, dc), axis=(0, 1))
    return n


def step(x: np.ndarray) -> np.ndarray:
    """One generation of Life (B3/S23) on the torus."""
    x = np.asarray(x, dtype=np.int64)
    n = neighbours(x)
    return ((n == 3) | ((x == 1) & (n == 2))).astype(np.int64)


def is_period2(a: np.ndarray, b: np.ndarray | None = None) -> bool:
    """F(a) = b and F(b) = a (with b = F(a) if not given)."""
    fa = step(a)
    if b is None:
        b = fa
    return bool(np.array_equal(fa, b) and np.array_equal(step(b), a))


def density(a: np.ndarray, b: np.ndarray | None = None) -> Fraction:
    """Average density over the two generations of a period-2 torus configuration."""
    if b is None:
        b = step(a)
    return Fraction(int(np.sum(a)) + int(np.sum(b)), 2 * a.size)


def cell_types(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Type of every cell: 0 = D (dead in both generations), 1 = X (live in generation 0 only),
    2 = Y (live in generation 1 only), 3 = S (stator, live in both).

    For a period-2 configuration, density - 1/2 = (#S - #D) / (2 N): rotor cells (X, Y) are neutral.
    """
    return np.asarray(a, dtype=np.int64) + 2 * np.asarray(b, dtype=np.int64)


def stator_dead_excess(a: np.ndarray, b: np.ndarray) -> int:
    """#S - #D; equal to 2 N (density - 1/2)."""
    ty = cell_types(a, b)
    return int(np.sum(ty == 3)) - int(np.sum(ty == 0))


def lattice_configuration(word_a, word_b, a: int, b: int) -> tuple[np.ndarray, np.ndarray, tuple]:
    """Torus pattern of a configuration invariant under the translation (a, b).

    A configuration invariant under a primitive vector (a, b) is determined by a bi-infinite word:
    the cell in column i, row j has the value ``word[b i - a j]``.  If the word has period L, the
    configuration is also invariant under (L, 0) and (0, L), so it is a pattern on the L x L torus
    (usually not the smallest torus, but always a correct one).

    Returns ``(A, B, (L, L))`` with ``A[j, i] = word_a[(b i - a j) mod L]`` and likewise B.
    """
    wa = np.asarray(word_a, dtype=np.int64)
    wb = np.asarray(word_b, dtype=np.int64)
    L = len(wa)
    assert len(wb) == L
    i = np.arange(L)[None, :]
    j = np.arange(L)[:, None]
    idx = (b * i - a * j) % L
    return wa[idx], wb[idx], (L, L)

"""The Life rule and the basic facts about period-2 configurations."""
from fractions import Fraction

import numpy as np

from gol_density import life


def test_block_is_a_still_life():
    x = np.zeros((6, 6), dtype=int)
    x[2:4, 2:4] = 1
    assert np.array_equal(life.step(x), x)


def test_stripes_have_density_one_half():
    x = np.zeros((8, 8), dtype=int)
    x[::2, :] = 1                      # full rows alternate with empty rows
    assert np.array_equal(life.step(x), x)
    assert life.density(x) == Fraction(1, 2)
    assert life.stator_dead_excess(x, x) == 0


def test_double_stripes_are_complementary():
    x = np.zeros((8, 8), dtype=int)
    x[0::4, :] = 1
    x[1::4, :] = 1                     # rows 1100
    y = life.step(x)
    assert np.array_equal(y, 1 - x) and life.is_period2(x, y)
    assert life.density(x, y) == Fraction(1, 2)
    assert (life.cell_types(x, y) % 3 != 0).all()      # every cell is a rotor (type 1 or 2)


def test_density_identity():
    """density - 1/2 = (#S - #D) / (2 N) for any pair of configurations."""
    rng = np.random.default_rng(0)
    a, b = rng.integers(0, 2, (7, 9)), rng.integers(0, 2, (7, 9))
    lhs = Fraction(int(a.sum() + b.sum()), 2 * a.size) - Fraction(1, 2)
    assert lhs == Fraction(life.stator_dead_excess(a, b), 2 * a.size)


def test_lattice_configuration_is_invariant():
    rng = np.random.default_rng(3)
    L, (a, b) = 15, (4, 1)
    w = rng.integers(0, 2, L)
    A, _, _ = life.lattice_configuration(w, w, a, b)
    # translation by (a, b): column + a, row + b
    assert np.array_equal(np.roll(A, (b, a), axis=(0, 1)), A)

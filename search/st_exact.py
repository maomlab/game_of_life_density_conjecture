"""Exact certificate with c = 88/171 for oscillators of every period on the 21-cell window
(lower layer t = -1: 4x3 block, upper layer t = 0: its central 3x3 block); see exact_lp.py.
usage: python3 st_exact.py [tol] [DEN] [outfile.pkl]"""
import sys
from fractions import Fraction as F
from exact_lp import exact_cert
from st_shapes import window, SHAPES

if __name__ == "__main__":
    # SHAPE (environment) selects the window; c* is recognised from the IPM value unless it is
    # the default 21-cell window, whose value 88/171 is known
    import os
    shape = os.environ.get("SHAPE", "lower 4x3 / upper 3x3")
    W, cons, terms = window(*SHAPES[shape])
    exact_cert(W, cons, terms, F(88, 171) if shape == "lower 4x3 / upper 3x3" else None,
               tol=float(sys.argv[1]) if len(sys.argv) > 1 else 1e-6,
               DEN=int(sys.argv[2]) if len(sys.argv) > 2 else 171 * 10 ** 5,
               out=sys.argv[3] if len(sys.argv) > 3 else None)

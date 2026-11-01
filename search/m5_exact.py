"""Exact single-phase certificate with c = 8/15 on the 21-cell pair window
(layer 0: 4x3 block, layer 1: the central 3x3 block); see exact_lp.py.
usage: python3 m5_exact.py [tol] [DEN] [outfile.pkl]"""
import sys
from fractions import Fraction as F
from exact_lp import exact_cert
from m5_shapes import window, R43, R33

if __name__ == "__main__":
    W, cons, terms = window(R43, R33)
    exact_cert(W, cons, terms, F(8, 15),
               tol=float(sys.argv[1]) if len(sys.argv) > 1 else 1e-6,
               DEN=int(sys.argv[2]) if len(sys.argv) > 2 else 15 * 10 ** 6,
               out=sys.argv[3] if len(sys.argv) > 3 else None)

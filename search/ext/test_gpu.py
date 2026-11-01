import sys, time
sys.path.insert(0, '..')
import numpy as np
from lp3dcut import enum_window
from smooth_lp import index_terms
from smooth_gpu import SmoothGPU
pats = enum_window(3, 3, 2, partial=True)
val, terms = index_terms(pats, 3, 3, 2)
S = SmoothGPU(val, terms)
ub, x = S.solve()
print("RESULT", ub)

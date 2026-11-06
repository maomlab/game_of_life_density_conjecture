"""Option C1: which configurations can be capped, by cut direction (horizontal cuts capped above and below,
vertical cuts by the transpose), and are the uncappable ones complementary (phase 1 = not phase 0)?
usage (from search/gadget): [MAXN=16] python3 cap_classify.py"""
import os, sys
sys.path.insert(0, '.')

os.environ['MAXN'] = os.environ.get('MAXN', '16')
import numpy as np
import strip_wire as sw
from cap_test import configs
from cap_exact import cappable
good = sw.good_table()
from collections import Counter
stat = Counter()
shown = 0
for name, C in configs():
    if name.endswith('flipped'):
        continue
    _, qy, qx = C.shape
    comp = bool(np.array_equal(C[1], 1 - C[0]))
    still = int(((C[0] == C[1])).sum())            # stator cells
    capH = any(cappable(good, C, y0, L) for y0 in range(qy) for L in range(6))
    Ct = np.ascontiguousarray(C.transpose(0, 2, 1))
    capV = any(cappable(good, Ct, y0, L) for y0 in range(qx) for L in range(6))
    # both vertical orientations: a cut capped below = the flipped configuration capped above
    Cf = np.ascontiguousarray(C[:, ::-1, :]); Ctf = np.ascontiguousarray(Ct[:, ::-1, :])
    capH = capH and any(cappable(good, Cf, y0, L) for y0 in range(qy) for L in range(6))
    capV = capV and any(cappable(good, Ctf, y0, L) for y0 in range(qx) for L in range(6))
    capp = capH or capV
    stat[(comp, capH, capV)] += 1
    if not capp and not comp and shown < 4:
        shown += 1
        print(name, 'stator cells', still, 'of', qy * qx)
        for t in (0, 1):
            print("\n".join("  " + "".join('#' if v else '.' for v in row) for row in C[t]))
            print()
print("(complementary, horizontal cut capped above and below, vertical cut capped both sides) within 5 rows:", dict(stat))

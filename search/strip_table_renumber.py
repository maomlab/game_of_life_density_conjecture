"""The table SKEL_TABLE in the numbering of the certificates of search/strip_group_cert.py (states as first visited, one reject state), for
the check by search/strip_bf_implicit.py (2026-12-25).  usage: python3 search/strip_table_renumber.py TABLE.npz OUT.npz"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
from gol_density import strips as S  # noqa: E402

T = np.load(sys.argv[1])['tab'].tolist()
sk = S.Skeleton(lambda s, g: S.DEAD if s == S.DEAD or T[s][g] < 0 else T[s][g], 0, 'table')
new = np.asarray(S.skeleton_table(sk)).astype(np.int32)
np.savez_compressed(sys.argv[2], tab=new)
print(len(T), '->', len(new), 'states; rows of -1 only:', int((new < 0).all(axis=1).sum()))

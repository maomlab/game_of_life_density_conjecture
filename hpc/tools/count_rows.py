"""Rows of the LP for tables on BASE_CLASSES, without solving it.  usage (env BASE_CLASSES=): count_rows.py TABLE.npz..."""
import os, sys, tempfile
sys.path[:0] = ['search', 'src']
import numpy as np
import strip_implicit_lp as L
W = L.read_classes(os.environ['BASE_CLASSES'])
for f in sys.argv[1:]:
    with tempfile.TemporaryDirectory(dir='/tmp') as td:
        e = L.edges(W, np.load(f)['tab'].astype(np.int64), os.path.join(td, 'e'))
        print(f"ROWS {os.path.basename(f)}: {len(e['c']) / 1e6:.2f} M, {len(np.load(f)['tab'])} states", flush=True)

"""Run the certificate export (search/strip_lean_export3.py) and the soundness export
(search/strip_lean_alive_export.py) in one process, building the skeleton once (roadmap S.6d,
2026-12-11).  Both scripts build the extension skeletons, their product and the word factor; for A3
that took 3.3 h in unit 94, so the builders are memoized here (by the window set's bytes and by the
identity of the skeleton objects, which the memoized builders return unchanged).

usage: [WORDS=...] python3 search/strip_lean_export_all.py NAME ALIVE CLASSES.json CERT_exact.npz OUTDIR/ [DEPTH]
(the environment of both scripts applies: CHUNK_BITS, SHARD_MB, BLOCK, PER_FILE, DESC; PACK=2 is set
for the soundness tables)"""
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import strips as S  # noqa: E402


def memo(f):
    cache = {}

    def key(x):
        if isinstance(x, np.ndarray):
            return ('nd', x.dtype.str, x.shape, x.tobytes())
        if isinstance(x, (int, float, str, bool, type(None))):
            return x
        return ('id', id(x))

    def g(*a, **k):
        kk = tuple(key(x) for x in a) + tuple((n, key(v)) for n, v in sorted(k.items())) + (os.environ.get('WORDS'),)
        if kk not in cache:
            t0 = time.time()
            cache[kk] = f(*a, **k)
            print(f'[memo] {f.__name__}: built in {time.time() - t0:.0f}s', flush=True)
        return cache[kk]
    return g


for fn in ('extension_skeleton', 'product_skeleton', 'with_words_env', 'skeleton_table'):
    setattr(S, fn, memo(getattr(S, fn)))

if __name__ == '__main__':
    name, alive, classes, cert, outdir = sys.argv[1:6]
    depth = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    os.environ['STRIP_CLASSES'] = classes
    os.environ['PACK'] = '2'
    import strip_lean_alive_export
    import strip_lean_export3
    strip_lean_export3.main(name, classes, cert, outdir, depth)
    strip_lean_alive_export.main(alive, name, depth, outdir)

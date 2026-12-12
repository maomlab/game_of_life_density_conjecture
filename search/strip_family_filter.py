"""F.0/F.2 (2026-12-12): does a cooperating defect family survive a deeper extension skeleton?

For each family X (from strip_defect_families.py), the depth-D product of BASE + X restricted to its cycles
(strip_cycle_core.classes_on_cycles, one round): the classes of X still read on cycle edges.  Rigorous for
configurations with windows in BASE + X: a class of X off the cycles has frequency 0 there.  A family
whose survivors are empty dies at depth D; a nonempty survivor set is itself a (smaller) family.

usage: python3 search/strip_family_filter.py DEPTH OUT.jsonl BASE.json FAMILIES.jsonl [MIN_SIZE]
(resumable; families are deduplicated; MIN_SIZE skips smaller families)"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from strip_cycle_core import classes_on_cycles  # noqa: E402


def main(depth, out, base_path, fam_path, min_size=1):
    depth, min_size = int(depth), int(min_size)
    base = sorted(int(c) for c in json.load(open(base_path)))
    fams = []
    for line in open(fam_path):
        r = json.loads(line)
        f = tuple(sorted(r.get('survivors', r.get('family'))))
        if len(f) >= min_size and f not in fams:
            fams.append(f)
    done = {tuple(json.loads(line)['family']) for line in open(out)} if os.path.exists(out) else set()
    adm = pairwin.admissible_table()
    canon = pairwin.canon_table()
    for f in fams:
        if f in done:
            continue
        t0 = time.time()
        X = [int(x, 16) for x in f]
        W = np.intersect1d(pairwin.class_members(base + X), np.flatnonzero(adm))
        on, size = classes_on_cycles(W, depth)
        oncls = set(int(c) for c in np.unique(canon[on]))
        surv = sorted(f'0x{c:05x}' for c in X if c in oncls)
        rec = {'family': list(f), 'depth': depth, 'survivors': surv, 'n_survivors': len(surv),
               'base_on_cycles': len(oncls & set(base)), **size, 'seconds': round(time.time() - t0, 1)}
        print(json.dumps(rec), flush=True)
        with open(out, 'a') as fh:
            fh.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main(*sys.argv[1:])

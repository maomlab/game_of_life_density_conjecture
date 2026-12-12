"""Explicit density-1/2 witnesses for the ground-state classes of a sector  (2026-12-12).

A class lies in A_inf (it occurs in some period-2 configuration of density exactly 1/2) as soon as one
such configuration is exhibited.  For the 165-class sector of unit 103, `csrc/band_tight_all.c` with
BG_DUMP_CLS writes, for every class it meets on a genuine band of the tight set T-hat, one vertical cycle
of row pairs; this script collects them (lowest period first) into one JSON file and re-checks every one
from scratch with `band_dump_check.check`: Conway's rule in both directions on the unrolled torus, every
3x3 pair window in the sector, #S = #D exactly (density 1/2), and at least one window of the class.

  collect: python3 search/ground_witnesses.py collect OUT.json CLASSES.json CLS_LIST.json DIR/p1 DIR/p2 ...
           (DIR/pK/d.<k> is the dump of class index k at period K; CLS_LIST maps indices to classes)
  check:   python3 search/ground_witnesses.py check WITNESSES.json CLASSES.json
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
from band_dump_check import CANON, check  # noqa: E402


def verify(dump, reps, c):
    r = check(dump, reps, {c})
    return r, bool(r['ok'] and r['S'] == r['D'] and r['X_windows'] > 0)


def main():
    mode = sys.argv[1]
    if mode == 'collect':
        out, classes, cls_list, dirs = sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5:]
        reps = set(int(CANON[int(r)]) for r in json.load(open(classes)))
        cl = json.load(open(cls_list))
        W = {}
        for d in dirs:
            for k, c in enumerate(cl):
                f = os.path.join(d, f'd.{k}')
                key = f'{c:#07x}'
                if key in W or not os.path.exists(f):
                    continue
                txt = open(f).read()
                r, ok = verify(txt, reps, c)
                if not ok:
                    print(f'{key}: dump {f} FAILS the check: {({k2: v for k2, v in r.items() if k2 not in ("g0", "g1")})}')
                    continue
                W[key] = {'dump': txt, 'torus': [r['P'], r['H']], 'class_windows': r['X_windows'],
                          'windows': r['windows']}
        json.dump({'sector': os.path.basename(classes), 'witnesses': W}, open(out, 'w'), indent=0)
        print(f'{len(W)} witnesses written to {out}')
    elif mode == 'check':
        D = json.load(open(sys.argv[2]))
        reps = set(int(CANON[int(r)]) for r in json.load(open(sys.argv[3])))
        bad = 0
        for key, w in sorted(D['witnesses'].items()):
            r, ok = verify(w['dump'], reps, int(key, 16))
            bad += not ok
            print(f"{key}: torus {r.get('P')} x {r.get('H')}, {r.get('X_windows')} of {r.get('windows')} windows in the class,"
                  f" S = D = {r.get('S')}: {'ok' if ok else 'FAIL'}")
        print(f"{len(D['witnesses']) - bad} of {len(D['witnesses'])} witnesses verified "
              f"(Conway's rule both ways, windows in the sector, #S = #D, class present)")
        sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()

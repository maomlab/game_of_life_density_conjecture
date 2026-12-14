"""Iterated cycle core on an implicit product ([WS] E.3 / W.2, 2026-12-13).

The rounds of search/strip_cycle_core.py (same rigour: B.13(a)), but each round runs csrc/implicit_core.c:
no Python skeleton, no joint up x down table, no edge list.  The upward extension automaton comes from
csrc/ext_automaton2.c (EXT_CACHE_DIR caches it on disk), the downward one is the upward one of depth CORE_DD
(default DEPTH) read on flipped letters, and the product's strong components come from Pearce's algorithm over
generated successors.  Memory ~40-60 bytes per product vertex.

usage: [CORE_DD=d] [IMPLICIT_CAP=slots] [IMPLICIT_MAXCAP=slots] python3 search/strip_core_implicit.py DEPTH OUT.json [CLASSES.json] [MAX_ROUNDS]"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time

import numpy as np

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, os.path.join(ROOT, 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


def exe(name):
    src, out = os.path.join(ROOT, 'csrc', name + '.c'), os.path.join(ROOT, 'bin', name)
    if not os.path.exists(out) or os.path.getmtime(out) < os.path.getmtime(src):
        os.makedirs(os.path.dirname(out), exist_ok=True)
        subprocess.run(['cc', '-O3', '-o', out, src], check=True)
    return out


def up_table(wl, depth, td):
    """ext_automaton2's output file for the window table wl at this depth (cached under EXT_CACHE_DIR)."""
    cache = os.environ.get('EXT_CACHE_DIR')
    fc = os.path.join(cache, f'ext{depth}_{hashlib.sha1(wl.tobytes()).hexdigest()[:16]}.bin') if cache else None
    if fc and os.path.exists(fc):
        return fc
    fw, fo = os.path.join(td, 'wl.bin'), os.path.join(td, f'up{depth}.bin')
    wl.tofile(fw)
    subprocess.run([exe('ext_automaton2'), fw, str(depth), fo], check=True, capture_output=True)
    if fc:
        os.makedirs(cache, exist_ok=True)
        subprocess.run(['cp', fo, fc + '.tmp'], check=True)
        os.replace(fc + '.tmp', fc)
    return fo


def on_cycles(W, du, dd):
    wl = np.zeros(1 << 18, dtype=np.uint8)
    keys = np.empty(len(W), dtype=np.int64)
    for i, code in enumerate(map(int, W)):
        l, m, r = S.window_letters(code)
        keys[i] = (l << 12) | (m << 6) | r
    wl[keys] = 1
    cap = int(os.environ.get('IMPLICIT_CAP', str(1 << 24)))
    with tempfile.TemporaryDirectory(dir=os.environ.get('TMPDIR')) as td:
        t0 = time.time()
        fu = up_table(wl, du, td)
        fd = fu if dd == du else up_table(wl, dd, td)
        tb = time.time() - t0
        fwl, fo = os.path.join(td, 'wl_core.bin'), os.path.join(td, 'onc.bin')
        wl.tofile(fwl)
        while True:
            p = subprocess.run([exe('implicit_core'), fwl, fu, fd, fo], env=dict(os.environ, IMPLICIT_CAP=str(cap)),
                               capture_output=True, text=True)
            if p.returncode == 3:
                cap *= 4
                if cap > int(float(os.environ.get('IMPLICIT_MAXCAP', '1e18'))):
                    return None, {'too_large': True, 'slots_tried': cap // 4, 'up_states': int(np.fromfile(fu, dtype=np.int32, count=1)[0])}
                print(f'  table full: retry with {cap} slots', flush=True)
                continue
            if p.returncode != 0:
                raise RuntimeError(p.stderr[-2000:])
            break
        stats = json.loads(p.stdout.strip().splitlines()[-1])
        stats['automaton_seconds'] = round(tb, 1)
        onc = np.fromfile(fo, dtype=np.uint8)
    return W[onc[keys] == 1], stats


def main(depth, out, classes=None, rounds=50):
    depth, rounds = int(depth), int(rounds)
    dd = int(os.environ['CORE_DD']) if os.environ.get('CORE_DD') else depth
    adm = np.flatnonzero(pairwin.admissible_table())
    cls = ([int(c) for c in json.load(open(classes))] if classes else [int(c) for c in pairwin.classes(pairwin.admissible_table())])
    hist = []
    for r in range(rounds):
        t0 = time.time()
        W = np.intersect1d(pairwin.class_members(cls), adm)
        on, size = on_cycles(W, depth, dd)
        if on is None:
            hist.append(dict(round=r + 1, classes=len(cls), windows=int(len(W)), **size))
            print(json.dumps(hist[-1]), flush=True)
            json.dump({'depth': depth, 'down_depth': dd, 'rounds': hist, 'core': cls, 'fixpoint': False,
                       'too_large': True, 'implicit': True}, open(out, 'w'))
            return
        keep = sorted(int(c) for c in np.unique(pairwin.canon_table()[on]))
        rec = dict(round=r + 1, classes=len(cls), windows=int(len(W)), on_cycle_classes=len(keep), **size,
                   seconds=round(time.time() - t0, 1))
        print(json.dumps(rec), flush=True)
        hist.append(rec)
        done = len(keep) == len(cls)
        cls = keep
        json.dump({'depth': depth, 'down_depth': dd, 'rounds': hist, 'core': cls, 'fixpoint': done, 'implicit': True},
                  open(out, 'w'))
        if done:
            break


if __name__ == '__main__':
    main(*sys.argv[1:])

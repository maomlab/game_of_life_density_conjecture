"""Roadmap S.4 probe (2026-12-09): skeleton sizes of pruning/memory splits for a blowup group.
W = BASE + EXTRA.  Compares the product E_d(W)up x E_d(W)down (the current skeleton) with
  - E_d'(W) for d' < d (sound, weaker pruning);
  - M x A: M = E_d(BASE) up x down with the reject state replaced by an absorbing non-rejecting
    'lost' state (memory only; never rejects, so soundness rests on A), A = E_d'(W) up x down.
usage: [RESET=1] [ONLY_SPLIT=1] python3 search/strip_split_size.py OUT.jsonl BASE_CLASSES.json EXTRA_HEX[+..] [D] [D']"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

LOST = ('lost',)


def no_reject(sk):
    """sk with its reject state replaced by an absorbing non-rejecting state."""
    def fn(s, g):
        if s == LOST:
            return LOST
        n = sk.step(s, g)
        return LOST if sk.dead(n) else n
    return S.Skeleton(fn, 0, f'noreject({sk.label})')


def reset(sk):
    """[SR def:reset] without the flag: where sk would reject, restart from the start state reading the
    current letter (and stay at the start if even that rejects).  Never rejects."""
    def fn(s, g):
        n = sk.step(s, g)
        if sk.dead(n):
            n = sk.step(0, g)
            if sk.dead(n):
                n = 0
        return n
    return S.Skeleton(fn, 0, f'reset({sk.label})')


def main(out, base_json, extra, d='4', d2='3'):
    d, d2 = int(d), int(d2)
    adm = np.flatnonzero(pairwin.admissible_table())
    base = [int(r) for r in json.load(open(base_json))]
    W = np.intersect1d(pairwin.class_members(base + [int(x, 16) for x in extra.split('+')]), adm)
    Wb = np.intersect1d(pairwin.class_members(base), adm)
    rec = {'base': os.path.basename(base_json), 'extra': extra, 'd': d, 'd2': d2}
    t0 = time.time()
    mem = reset if os.environ.get('RESET') else no_reject
    tag = 'o' if os.environ.get('RESET') else '*'
    for name, parts in (
            (f'E{d2}(W)', lambda: [S.extension_skeleton(W, d2, 'up'), S.extension_skeleton(W, d2, 'down')]),
            (f'E{d}(base){tag} x E{d2}(W)', lambda: [mem(S.extension_skeleton(Wb, d, 'up')),
                                                mem(S.extension_skeleton(Wb, d, 'down')),
                                                S.extension_skeleton(W, d2, 'up'), S.extension_skeleton(W, d2, 'down')])):
        if os.environ.get('ONLY_SPLIT') and 'x' not in name:
            continue
        ps = parts()
        sk = S.product_skeleton(*ps)
        S.skeleton_table(sk)
        rec[name] = {'parts': [int(p.K) for p in ps], 'K': int(sk.K), 'seconds': round(time.time() - t0)}
        print(name, rec[name], flush=True)
    with open(out, 'a') as f:
        f.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main(*sys.argv[1:])

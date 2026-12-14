"""R.1 (2026-12-11): top versus bottom word statistics of a decoded fake [structure note thm:necklace].
The interior dual of search/strip_fake_class.py is a circulation x on the product graph (69 classes +
CLASSES at DEPTH).  Its Markov measure (edge e followed by e' out of dst(e) with probability
x(e') / outflow) is a shift-invariant measure on bands; read the top row-pair letter TOP[c] and the bottom
one BOT[c] of each column.  For word lengths l = 1..LMAX report max_w |nu_top[w] - nu_bot[w]| and the
leading words.  A fake whose top and bottom processes agreed would be a genuine mixture (thm:necklace a);
the shortest distinguishing length is the memory a word automaton must add (thm:necklace c).
usage: DEPTH=4 python3 search/strip_fake_words.py FAKE.npz CLASS_HEX[+...] [LMAX]"""
import collections
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
z = np.load(sys.argv[1])
group = [int(x, 16) for x in sys.argv[2].split('+')]
LMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 10
depth = int(os.environ.get('DEPTH', '4'))
base = [int(r) for r in json.load(open(os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json')))]
adm = np.flatnonzero(pairwin.admissible_table())
W = np.intersect1d(pairwin.class_members(base + group), adm)
sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
if os.environ.get('WORDS'):   # the R.2 word factor (Aho-Corasick), as in strip_group_cert.py
    sk = S.with_words_env(sk)
PA = S.build_product_arrays(W, sk)
dual = np.asarray(z['dual'])[:PA.nedges]
TOP, BOT = S._topbot()
use = np.flatnonzero((PA.kind == 0) & (PA.chi != 127) & (dual > 1e-12 * dual.max()))
x = dual[use] / dual[use].sum()
src, dst, c = PA.src[use], PA.dst[use], PA.c[use]
out = collections.defaultdict(list)
for i in range(len(use)):
    out[int(src[i])].append(i)
outflow = {v: sum(x[i] for i in es) for v, es in out.items()}
# imbalance of the measure itself (a circulation: inflow = outflow)
inflow = collections.defaultdict(float)
for i in range(len(use)):
    inflow[int(dst[i])] += x[i]
print(f'K {sk.K}; support {len(use)} edges; max |in - out| {max(abs(inflow[v] - outflow.get(v, 0)) for v in inflow):.2e}', flush=True)
res = []
for side, LET in (('top', TOP), ('bot', BOT)):
    # f[(edge i, word)] = mass of paths of the current length ending with edge i, letters read
    f = {(i, (int(LET[c[i]]),)): x[i] for i in range(len(use))}
    stats = []
    for L in range(1, LMAX + 1):
        nu = collections.defaultdict(float)
        for (i, w), p in f.items():
            nu[w] += p
        stats.append(nu)
        if L == LMAX:
            break
        g = collections.defaultdict(float)
        for (i, w), p in f.items():
            v = int(dst[i])
            of = outflow.get(v, 0.0)
            if of <= 0:
                continue
            for j in out[v]:
                q = p * x[j] / of
                if q > 1e-15:
                    g[(j, w + (int(LET[c[j]]),))] += q
        f = g
        print(f'  {side} length {L + 1}: {len(f)} (edge, word) states', flush=True)
    res.append(stats)
for L in range(LMAX):
    nt, nb = res[0][L], res[1][L]
    words = set(nt) | set(nb)
    diff = sorted(((abs(nt.get(w, 0) - nb.get(w, 0)), w) for w in words), reverse=True)
    tot = sum(d for d, _ in diff)
    print(f'length {L + 1}: {len(words)} words; max |nu_top - nu_bot| {diff[0][0]:.3e}; L1 {tot:.3e}; '
          f'leading: ' + ', '.join(f"{''.join('%x' % g for g in w)} ({nt.get(w, 0):.2e} vs {nb.get(w, 0):.2e})" for _, w in diff[:int(os.environ.get('TOPN', '4'))]), flush=True)

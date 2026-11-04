"""The glue vocabulary of the family minimizers: does it reach a fixed point as |a| + |b| grows?

For each family (p2_family_core.py) the kappa* minimizers are the strongly connected components of
the tight edges (reduced cost 0 under the certificate potential) that carry glue.  Their glue
windows (3x3 pair windows outside the closed allowed set, both phase orders) are listed up to the
16 symmetries (the square's 8 and the phase swap; the allowed set is closed under them).  A family
whose minimizer glue is already in the vocabulary of smaller families adds no new local motif.
Writes the classes of each family to logs/p2_glue_vocab.json.
usage: python3 p2_glue_vocab.py A,B [A,B ...]   (run from search/)"""
import json
import sys
import numpy as np
import p2_glue_family as pf
from p2_family_core import PAIR, tables, debruijn_core, window_codes
from p2_kappa_glue import kappa_cycle
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components


def canon_table():
    idx = {q: k for k, q in enumerate(PAIR)}
    codes = np.arange(1 << 18)
    best = codes.copy()
    for sw in (False, True):
        for fx in (1, -1):
            for fy in (1, -1):
                for ph in (False, True):
                    out = np.zeros_like(codes)
                    for k, (i, j, t) in enumerate(PAIR):
                        i2, j2 = (j, i) if sw else (i, j)
                        out |= ((codes >> k) & 1) << idx[(fx * i2, fy * j2, 1 - t if ph else t)]
                    best = np.minimum(best, out)
    return best


def main():
    W, ok, adm = tables()
    canon = canon_table()
    vocab = {}
    per = {}
    for arg in sys.argv[1:]:
        a, b = (int(v) for v in arg.split(','))
        src, dst, wt, g, U, V, r = debruijn_core(a, b, W, ok, adm)
        G = pf.Graph(src, dst)
        lw, lg = wt[G.e], g[G.e]
        kap, _ = kappa_cycle(G, lw, lg, 1)
        p, q = kap.numerator, kap.denominator
        c, h = G.positive_cycle(q * (lw - 1) + p * lg)
        assert c is None
        h = -np.asarray(h, dtype=np.int64)
        red = q * (1 - lw) - p * lg + h[G.src] - h[G.dst]
        assert (red >= 0).all()
        t = red == 0
        n = len(G.nodes)
        M = csr_matrix((np.ones(int(t.sum())), (G.src[t], G.dst[t])), shape=(n, n))
        _, lab = connected_components(M, directed=True, connection='strong')
        crit = np.flatnonzero(t & (lab[G.src] == lab[G.dst]))
        e = G.e[crit]
        codes = np.r_[window_codes(U[e], V[e], a, b, r), window_codes(V[e], U[e], a, b, r)]
        glue = np.unique(canon[codes[~ok[codes]]])
        per[f"{a},{b}"] = [int(x) for x in glue]
        json.dump(per, open('logs/p2_glue_vocab.json', 'w'))
        new = [int(x) for x in glue if int(x) not in vocab]
        for x in new:
            vocab[x] = (a, b)
        comps = len(np.unique(lab[G.src[crit][lg[crit] > 0]]))
        print(f"({a},{b}) r={r}: kappa* = {kap}; {comps} glue minimizer component(s), "
              f"{len(glue)} glue classes, {len(new)} new; vocabulary {len(vocab)}", flush=True)


if __name__ == '__main__':
    main()

"""Where real glue crystals pay, seen by the best local 3x3 certificate (program A of ROADMAP).

The 3x3 trade-off certificate: transfers h (horizontal and vertical tables of p2avg_lp.setup) and
the smallest lam with

    slack(w) = 1 - val(w) - (A h)(w) >= -lam [w is glue]      on every admissible pair window w,

val = live centre cells over both phases (so 1 means density 1/2; lam = 1/2 is the relaxation's
phi/4 in these units).  On a torus the slacks of the windows (x, F x) sum to the deficit (missing
live cell-phases), whatever h is, so the map of slack shows where the local certificate sees the
payment: allowed windows have slack >= 0, glue windows down to -lam.  For each family crystal
(logs/p2_crystals_r9.json): total slack on glue windows (the debt), total positive slack, how many
windows carry it, and how far the positive slack sits from the glue.
usage: python3 p2_slack_map.py   (run from search/; writes logs/p2_slack_map.json)"""
import json
import numpy as np
import highspy
import scipy.sparse as sp
from p2avg_lp import setup
from certlib import admissible_patterns, keys
from p2_family_core import PAIR, CACHE


def tradeoff_certificate(W, cons, terms):
    pats = admissible_patterns(W, cons)
    ok = np.zeros(1 << 18, dtype=bool)
    ok[np.load(CACHE)] = True
    idx = {q: i for i, q in enumerate(W)}
    val = ((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)
    glue = (~ok[pats]).astype(float)
    N = len(pats)
    offs, nv = [], 1
    for d, pts in terms:
        offs.append(nv)
        nv += 1 << len(pts)
    r = np.arange(N)
    rows, cols, vals = [r], [np.zeros(N, dtype=np.int64)], [-glue]
    for (d, pts), o in zip(terms, offs):
        rows += [r, r]
        cols += [o + keys(pats, W, pts, d), o + keys(pats, W, pts, (0, 0, 0))]
        vals += [np.ones(N), -np.ones(N)]
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv))
    A.sum_duplicates()
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm")
    h.setOptionValue("run_crossover", "off")
    h.setOptionValue("ipm_optimality_tolerance", 1e-10)
    inf = highspy.kHighsInf
    L = highspy.HighsLp()
    L.num_col_, L.num_row_ = nv, N
    c = np.zeros(nv); c[0] = 1
    lo, hi = np.full(nv, -20.0), np.full(nv, 20.0)
    lo[0], hi[0] = 0, inf
    L.col_cost_, L.col_lower_, L.col_upper_ = c, lo, hi
    L.row_lower_, L.row_upper_ = np.full(N, -inf), 1.0 - val.astype(float)
    L.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    L.a_matrix_.start_, L.a_matrix_.index_ = A.indptr.astype(np.int32), A.indices.astype(np.int32)
    L.a_matrix_.value_ = A.data
    h.passModel(L)
    h.run()
    x = np.array(h.getSolution().col_value)
    return x[0], x, offs, ok


def main():
    W, cons, terms = setup(3, 3)
    assert [tuple(q) for q in W] == PAIR
    lam, x, offs, ok = tradeoff_certificate(W, cons, terms)
    print(f"3x3 trade-off certificate: lam = {lam:.6f} (cell-phase units; 1/2 = phi/4 in density)", flush=True)
    crys = json.load(open('logs/p2_crystals_r9.json'))
    out = {}
    for fam, v in crys.items():
        a, b = v['a'], v['b']
        for comp in v['comps']:
            if not comp['has_glue'] or not any(ch != '0' for ch in comp['glue']):
                continue
            w = [np.array([int(ch) for ch in comp[k]]) for k in ('w0', 'w1')]
            P = len(w[0])
            # the torus Z_P: cell k, neighbour (di, dj) at k + b di - a dj
            res = {}
            for tau in (0, 1):
                code = np.zeros(P, dtype=np.int64)
                for n, (di, dj, t) in enumerate(PAIR):
                    code |= w[(t + tau) % 2][(np.arange(P) + b * di - a * dj) % P].astype(np.int64) << n
                val = w[tau] + w[1 - tau]
                tr = np.zeros(P)
                for (d, pts), o in zip(terms, offs):
                    tr += x[o + keys(code, W, pts, d)] - x[o + keys(code, W, pts, (0, 0, 0))]
                slack = 1 - val - tr
                gl = ~ok[code]
                res[tau] = (slack, gl)
            slack = np.r_[res[0][0], res[1][0]]
            gl = np.r_[res[0][1], res[1][1]]
            deficit = P - int(w[0].sum() + w[1].sum())
            pos = slack > 1e-7
            debt = slack[gl].sum()
            print(f"({a},{b}) crystal P={P}, deficit {deficit}, glue {int(gl.sum())}: "
                  f"sum of slack {res[0][0].sum():.4f} / {res[1][0].sum():.4f} (= deficit per order); "
                  f"glue debt {debt:.3f} (mean {slack[gl].mean():.3f}, min {slack[gl].min():.3f}); "
                  f"positive slack {slack[pos].sum():.3f} on {int(pos.sum())} of {2 * P} windows "
                  f"({int((pos & gl).sum())} of them glue)", flush=True)
            out[f"{a},{b}"] = {"P": P, "slack": slack.tolist(), "glue": gl.tolist()}
    json.dump(out, open('logs/p2_slack_map.json', 'w'))


if __name__ == '__main__':
    main()

"""A band of glue crystal inside a density-1/2 history of the (3,2) family, joined at the cheapest
junctions.  With kappa* = p/q and the certificate potential h (as in search/p2_kappa_family_cert.py),
reduced costs red = q (1 - wt) - p g + h(u) - h(v) >= 0; the tight edges' strongly connected
components are the equality cases.  The closed walk: the cheapest path from a glue-free component C
into the crystal component, KC turns of the crystal, the cheapest path back, KG turns of C.  Summed
over the walk the h terms cancel, so q * deficit - p * glue = total reduced cost (the junction costs).
Writes junction.json: the two phase words and the bookkeeping.
usage (from search/, a few minutes): python3 ../paper/dangerous/figures/junction.py [A,B] [KC] [KG]"""
import json
import os
import sys
from collections import deque

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components, dijkstra

sys.path.insert(0, os.getcwd())
OUT = os.path.dirname(os.path.abspath(__file__))
args = sys.argv[1:]
a, b = (int(v) for v in (args[0] if args else "3,2").split(","))
KC = int(args[1]) if len(args) > 1 else 2
KG = int(args[2]) if len(args) > 2 else 4
sys.argv = [sys.argv[0]]
import p2_glue_family as pf  # noqa: E402
from p2_kappa_glue import kappa_cycle  # noqa: E402

W, ok, adm = pf.allowed_table((2, 3, 4, 5, 6))
ok[np.load("logs/p2_extra_allowed_33.npy")] = True
src, dst, wt, g, U, V, r = pf.debruijn(a, b, W, ok, adm)
G = pf.Graph(src, dst)
n, lw, lg = len(G.nodes), wt[G.e], g[G.e]
kap, _ = kappa_cycle(G, lw, lg, 1)
p, q = kap.numerator, kap.denominator
c, h = G.positive_cycle(q * (lw - 1) + p * lg)
assert c is None
h = -np.asarray(h, dtype=np.int64)
red = q * (1 - lw) - p * lg + h[G.src] - h[G.dst]
assert (red >= 0).all()
t = red == 0
M = csr_matrix((np.ones(int(t.sum())), (G.src[t], G.dst[t])), shape=(n, n))
_, lab = connected_components(M, directed=True, connection="strong")
crit = t & (lab[G.src] == lab[G.dst])
comps = {}
for cc in np.unique(lab[G.src[crit]]):
    e = np.flatnonzero(crit & (lab[G.src] == cc))
    comps[int(cc)] = (set(np.r_[G.src[e], G.dst[e]].tolist()), e, bool(lg[e].any()))
glue_c = [k for k, v in comps.items() if v[2]]
free_c = [k for k, v in comps.items() if not v[2]]
print(f"({a},{b}): kappa* = {kap}; components: {len(glue_c)} with glue, {len(free_c)} glue-free", flush=True)

# state graph with the cheapest parallel edge
best = {}
for k in range(len(G.e)):
    key = (int(G.src[k]), int(G.dst[k]))
    if key not in best or red[k] < red[best[key]]:
        best[key] = k
ks = np.array(list(best.values()))
R = csr_matrix((red[ks] + 1e-9, (G.src[ks], G.dst[ks])), shape=(n, n))


def path(S, T):
    """Cheapest path (list of edge indices) from the state set S to the state set T."""
    S, T = sorted(S), sorted(T)
    D, P = dijkstra(R, directed=True, indices=S, return_predecessors=True)
    i, j = np.unravel_index(np.argmin(D[:, T]), (len(S), len(T)))
    cost, end = D[i, T[j]], T[j]
    seq = [end]
    while seq[-1] != S[i]:
        seq.append(P[i, seq[-1]])
    seq = seq[::-1]
    return [best[(int(u), int(v))] for u, v in zip(seq, seq[1:])], round(float(cost))


def tight_walk(cc, s, tgt, min_len=0):
    """Tight edges of component cc from state s to state tgt (BFS), at least min_len edges."""
    _, e, _ = comps[cc]
    adj = {}
    for k in e:
        adj.setdefault(int(G.src[k]), []).append(int(k))
    # the component's cycle through s: walk until back at tgt after >= min_len steps (BFS on (state, steps))
    prev = {(s, 0): None}
    dq = deque([(s, 0)])
    while dq:
        u, l = dq.popleft()
        if u == tgt and l >= min_len:
            out, key = [], (u, l)
            while prev[key] is not None:
                k, key = prev[key]
                out.append(k)
            return out[::-1]
        for k in adj.get(u, []):
            nk = (int(G.dst[k]), min(l + 1, min_len))
            if nk not in prev:
                prev[nk] = (k, (u, l))
                dq.append(nk)
    raise ValueError("no tight walk")


crys = glue_c[0]
cands = []
for f in free_c:
    p_in, c_in = path(comps[f][0], comps[crys][0])
    p_out, c_out = path(comps[crys][0], comps[f][0])
    cands.append((c_in + c_out, f, p_in, c_in, p_out, c_out))
cost, f, p_in, c_in, p_out, c_out = min(cands, key=lambda x: (x[0], -len(comps[x[1]][0])))
s_in, s_out = int(G.dst[p_in[-1]]), int(G.src[p_out[0]])
g_in, g_out = int(G.dst[p_out[-1]]), int(G.src[p_in[0]])
period_c = len(comps[crys][1])
period_f = len(comps[f][1])
walk = (p_in + tight_walk(crys, s_in, s_out, KC * period_c) + p_out
        + tight_walk(f, g_in, g_out, KG * period_f))
E = G.e[np.array(walk)]
w0 = "".join(str((int(U[k]) >> r) & 1) for k in E)
w1 = "".join(str((int(V[k]) >> r) & 1) for k in E)
L = len(walk)
deficit = L - int(lw[walk].sum())
glue = int(lg[walk].sum())
tot = int(red[walk].sum())
assert q * deficit - p * glue == tot
print(f"glue-free component with {len(comps[f][0])} states; junction in {c_in}, out {c_out} (units 1/{q});"
      f" walk length {L}, deficit {deficit}, glue {glue} of {2 * L}; q deficit - p glue = {tot}", flush=True)
json.dump({"a": a, "b": b, "kappa": [p, q], "w0": w0, "w1": w1, "deficit": deficit, "glue": glue,
           "cost_in": c_in, "cost_out": c_out, "crystal_turns": KC, "background_turns": KG,
           "glue_per_pos": [int(x) for x in g[E]]},
          open(f"{OUT}/junction.json", "w"))

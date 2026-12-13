"""How fast does the extension skeleton forget a restart?  For random walks on the cycle edges of the
product graph, restart the skeleton at column j from its start state (a free side column, as at a run
end in a glued configuration) and count the letters m until its state equals the walk's own state.
Gluing at moving run ends costs O(m) potential terms per row; m = infinity means unbounded."""
import os, sys, json, time
import numpy as np, scipy.sparse as sp
from scipy.sparse.csgraph import connected_components
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
sys.path.insert(0, ROOT + '/src')
from gol_density import strips as S, pairwin
depth = int(sys.argv[1]); extra = [int(x, 16) for x in sys.argv[2:]]
base = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', ROOT + '/hpc/units/data/support_A2D_3x10.json')))]
classes = base + [c for c in extra if c not in base]
W = np.intersect1d(pairwin.class_members(classes), np.flatnonzero(pairwin.admissible_table()))
parts = {'up': S.extension_skeleton(W, depth, 'up'), 'down': S.extension_skeleton(W, depth, 'down')}
sk = S.product_skeleton(parts['up'], parts['down'])
S.skeleton_table(sk)
PA = S.build_product_arrays(W, sk)
n, m = PA.nverts, PA.nedges
G = sp.csr_matrix((np.ones(m), (PA.src, PA.dst)), shape=(n, n))
_, lab = connected_components(G, directed=True, connection='strong')
sz = np.bincount(lab)
keep = (lab[PA.src] == lab[PA.dst]) & (sz[lab[PA.src]] > 1) & (PA.kind == 0)
E = np.flatnonzero(keep)
print(f'{len(classes)} classes, depth {depth}: K {sk.K}, {len(E)} cycle edges', flush=True)
TOP, BOT = S._topbot()
order = np.argsort(PA.src[E], kind='stable'); Es = E[order]
starts = np.searchsorted(PA.src[Es], np.arange(n + 1))
rng = np.random.default_rng(1)
big = np.flatnonzero(sz == sz.max())[0]
def walk(L):
    v = rng.choice(np.flatnonzero(lab == lab[PA.src[E[rng.integers(len(E))]]]))
    out = []
    for _ in range(L):
        a, b = starts[v], starts[v + 1]
        if a == b:
            return out
        e = Es[rng.integers(a, b)]
        out.append(e); v = PA.dst[e]
    return out
res = {'top': [], 'parts': {nm: [] for nm in parts}, 'cost': []}
PHI = None
if os.environ.get('PHI'):
    # (2026-12-13) phi of an exact certificate on this skeleton (phiD / D, shape (K, 16)): the potential
    # discrepancy sum_t phi(k_restart_t, g_t) - phi(k_walk_t, g_t) over the letters before the sync
    z = np.load(os.environ['PHI'])
    PHI = z['phiD'].astype(float) / float(z['D'])
    if os.environ.get('PHI_FREE0'):
        PHI[np.abs(PHI) > 999] = 0.0        # entries off the cycles are unconstrained (box bound): set to 0
    assert PHI.shape[0] >= sk.K, (PHI.shape, sk.K)
MAXM = 400
for trial in range(300):
    ws = walk(2 * MAXM + 50)
    if len(ws) < 2 * MAXM + 50:
        continue
    ws = np.array(ws)
    g = TOP[PA.c[ws]]; ks = PA.k[ws]
    j = 20
    st = 0; mm = None
    cost = 0.0
    for t in range(MAXM):
        if PHI is not None:
            cost += PHI[st, int(g[j + t])] - PHI[ks[j + t], int(g[j + t])]
        st = sk.step(st, int(g[j + t]))
        if st == ks[j + t + 1] if j + t + 1 < len(ks) else False:
            mm = t + 1; break
    res['top'].append(mm)
    if mm is not None:
        res['cost'].append(cost)
    elif PHI is not None:
        res.setdefault('nosync', []).append(cost)
    if mm is None and os.environ.get('SHOW'):
        w = ''.join('0123456789abcdef'[int(x)] for x in g[j:j + 120])
        print(f'  never synchronized: top letters {w}', flush=True)
    # each factor separately: run the factor from its start on the same letters, and from far back
    for nm, P in parts.items():
        far = 0
        for t in range(j + MAXM):
            far = P.step(far, int(g[t]))
            if t == j - 1:
                pass
        st = 0; far = 0; mm2 = None
        for t in range(j):
            far = P.step(far, int(g[t]))
        for t in range(MAXM):
            st = P.step(st, int(g[j + t])); far = P.step(far, int(g[j + t]))
            if st == far:
                mm2 = t + 1; break
        res['parts'][nm].append(mm2)
def summ(a):
    a = [x if x is not None else -1 for x in a]
    a = np.array(a)
    ok = a[a > 0]
    return f'n {len(a)}, never (> {MAXM}) {int((a < 0).sum())}, ' + (f'median {np.median(ok):.0f}, 90% {np.percentile(ok, 90):.0f}, max {ok.max()}' if len(ok) else '')
print('product skeleton, restart vs walk state:', summ(res['top']))
if PHI is not None and res.get('nosync'):
    print('phi discrepancy after', MAXM, 'letters on the never-synchronized walks:', ' '.join(f'{c:.3f}' for c in res['nosync']))
if PHI is not None and res['cost']:
    c = np.array(res['cost'])
    print(f'phi discrepancy over the unsynchronized letters (synchronized walks): median {np.median(c):.4f}, '
          f'mean |.| {np.abs(c).mean():.4f}, 90% |.| {np.percentile(np.abs(c), 90):.4f}, max |.| {np.abs(c).max():.4f}, '
          f'max {c.max():.4f}, min {c.min():.4f}')
for nm in parts:
    print(f'{nm} factor (depth {depth}), restart vs run from 20 letters earlier:', summ(res['parts'][nm]))

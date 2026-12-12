"""T.2 / [SR q:entropyT] (2026-12-12): spectral radius of the tight set T (step edges with slack below a
threshold) per strongly connected component.  usage: python3 search/m3_rho_T.py TIGHT.npz"""
import numpy as np, scipy.sparse as sp, sys
from scipy.sparse.csgraph import connected_components
from scipy.sparse.linalg import eigs
z = np.load(sys.argv[1])
n = int(z['nverts'])
for thr in (1e-9, 1e-5):
    m = (z['slack'] < thr) & (z['kind'] == 0)
    s, d = z['src'][m], z['dst'][m]
    A = sp.csr_matrix((np.ones(len(s)), (s, d)), shape=(n, n))
    nc, lab = connected_components(A, directed=True, connection='strong')
    sz = np.bincount(lab)
    best = []
    for c in np.argsort(-sz)[:400]:
        if sz[c] < 2:
            break
        idx = np.flatnonzero(lab == c)
        B = A[idx][:, idx]
        if B.nnz == len(idx):            # a simple cycle
            best.append((1.0, len(idx))); continue
        if len(idx) < 300:
            r = max(abs(np.linalg.eigvals(B.toarray())))
        else:
            r = abs(eigs(B + sp.identity(len(idx)), k=1, which='LM', return_eigenvectors=False, maxiter=20000)[0]) - 1
        best.append((float(r), len(idx)))
    best.sort(reverse=True)
    oncyc = int(sum(sz[sz > 1]))
    print(f'threshold {thr}: tight step edges {int(m.sum())}, SCC vertices {oncyc}, top (rho, size): {best[:6]}')
    r = best[0][0]
    print(f'  log rho_T = {np.log(r):.5f} per column; log2/28 = {np.log(2)/28:.5f}')

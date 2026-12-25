"""Exact eta = 0 certificate for the 69 classes plus a group of A3 classes, at depth 4.  (2026-12-06)

1. Carry the exact 69-class letter potentials phi over to the skeleton of the enlarged window set
   (as in search/strip_class_screen.py) and run the exact Bellman-Ford of `strips.lean_form`
   (eta = 0).  If it converges: done.
2. Otherwise the restricted LP: phi fixed on the new states paired with exactly one old state, free on
   the others (paired only with the dead state, or with several old states), vertex potentials free,
   eta = 0, minimize C; if that is infeasible, the full LP (all phi free) with eta = 0.  Saved in the format of search/strip_g3_resolve.py (OUT.npz) and rounded exactly
   on the tight subspace by search/strip_g3_exact.py (OUT_exact.npz: phiD, D).
Writes OUT_classes.json (the 69 + group representatives, for STRIP_CLASSES of the Lean exporters) and,
in case 1, OUT_exact.npz directly.
The base (default: the 69 classes and their exact certificate) can be any certified union:
BASE_CLASSES=..._classes.json BASE_CERT=..._exact.npz.
BONUS_CLASSES=HEX[,HEX...] BONUS_SCALE=b (2026-12-12, F.1): certify chi + (1/b) 1[window in those classes]
(exactly: b chi + 1[X]) instead of chi, i.e. the defect cost kappa >= 1/b [SR def:kappa] (no carry-over).
SKEL_TABLE=table.npy (2026-12-12, F.2): use a saved skeleton table for base + group (no carry-over).
CASCADE_CLASSES=classes.json (2026-12-14): the cascade skeleton of those classes at depths 1..DEPTH (nested
total restarts; search/strip_cascade_skel.py), read on the windows of base + group (no carry-over).
COUPLE_C=1 (2026-12-14, C-b/C-c): the rotation coupling as a per-window adjustment c(w) of chi with zero sum on
every D4 orbit, constant on the orbits of the SYM group (search/strip_cpl.py); unknowns u in the LP and in the
exact rounding, saved as uD (c(W[i]) D = U[i] @ uD).  Sound by D4 averaging, as search/strip_coupled_exact.py.
usage: python3 search/strip_group_cert.py OUT.npz CLASS_HEX[+CLASS_HEX...] [THRESH]"""
import collections
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
import strip_g3_exact  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
out = sys.argv[1]
group = [int(x, 16) for x in sys.argv[2].split('+') if x]
thresh = float(sys.argv[3]) if len(sys.argv) > 3 else -1e-7
t0 = time.time()
base = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json'))))]
group = [g for g in group if g not in base]
adm = np.flatnonzero(pairwin.admissible_table())
z = np.load(os.environ.get('BASE_CERT', os.path.join(ROOT, 'results/local/S69_depth4_exact_certificate.npz')))
phiD, D = z['phiD'], int(z['D'])
json.dump(base + group, open(out.replace('.npz', '_classes.json'), 'w'))


DEPTH = int(os.environ.get('DEPTH', '4'))   # (2026-12-11) DEPTH != 4: no carry-over (the base certificate is at depth 4)


def skel(classes, depth=DEPTH):
    W = np.intersect1d(pairwin.class_members(classes), adm)
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    return W, sk, S.skeleton_table(sk)


# (2026-12-11) no carry: skip the base skeleton and the joint run (at A3 scale an hour of Python, and a
# base certificate with a word factor is indexed by states of the word product, not of skel(base))
NO_CARRY = (bool(os.environ.get('SKIP_CARRY')) or DEPTH != 4 or bool(os.environ.get('BONUS_CLASSES'))
            or bool(os.environ.get('SKEL_TABLE')) or bool(os.environ.get('CASCADE_CLASSES')))
T0 = None if NO_CARRY else skel(base, 4)[2]
if os.environ.get('SKEL_TABLE'):
    # (2026-12-12, F.2) a saved skeleton table (int32 K x 16, -1 = reject) for exactly base + group, e.g. the
    # two-tier skeleton of search/strip_twotier.py; DEPTH is then ignored
    W = np.intersect1d(pairwin.class_members(base + group), adm)
    _T = np.load(os.environ['SKEL_TABLE'])

    def _tfn(s, g):
        if s == S.DEAD:
            return S.DEAD
        t = int(_T[s, g])
        return S.DEAD if t < 0 else t
    sk = S.Skeleton(_tfn, 0, 'table')
    T = S.skeleton_table(sk)
    print(f'SKEL_TABLE {os.environ["SKEL_TABLE"]}: K {sk.K}', flush=True)
elif os.environ.get('CASCADE_CLASSES'):
    # (2026-12-14) the cascade skeleton (search/strip_cascade_skel.py): the skeleton of the classes in
    # CASCADE_CLASSES at every depth 1..DEPTH with nested total restarts, read on the windows of base + group
    from strip_cascade_skel import cascade_skeleton
    W = np.intersect1d(pairwin.class_members(base + group), adm)
    Wsk = np.intersect1d(pairwin.class_members([int(r) for r in json.load(open(os.environ['CASCADE_CLASSES']))]), adm)
    sk = cascade_skeleton(Wsk, W, DEPTH, nested=not os.environ.get('NO_NEST'), log=lambda m: print(m, flush=True))
    T = S.skeleton_table(sk)
    print(f'CASCADE {os.environ["CASCADE_CLASSES"]} depth {DEPTH}: K {sk.K}', flush=True)
else:
    W, sk, T = skel(base + group)
if os.environ.get('FORBID'):  # (2026-12-16, [CA] I.1) sound pruning on all windows (search/strip_forbid.py)
    from strip_forbid import forbid_factor
    sk = S.product_skeleton(sk, forbid_factor(int(os.environ['FORBID']), log=lambda m: print(m, flush=True)))
    T = S.skeleton_table(sk)
    print(f'FORBID {os.environ["FORBID"]}: K {sk.K}', flush=True)
if os.environ.get('WORDS'):   # (2026-12-11, R.2) memory-only refinement by an Aho-Corasick word automaton
    sk = S.with_words_env(sk)
    T = S.skeleton_table(sk)
    print(f'WORDS {os.environ["WORDS"]}: K {sk.K}', flush=True)
K = sk.K
rel = collections.defaultdict(set)
seen, stack = {(0, 0)}, ([] if NO_CARRY else [(0, 0)])
while stack:
    a, b = stack.pop()
    rel[a].add(b)
    for g in range(16):
        na = int(T[a, g])
        if na < 0:
            continue
        nb = int(T0[b, g]) if b >= 0 else -1
        if (na, nb) not in seen:
            seen.add((na, nb))
            stack.append((na, nb))
phi1 = np.zeros((K, 16), dtype=np.int64)
fixed = np.zeros(K, dtype=bool)
for a, bs in (() if NO_CARRY else rel.items()):
    live = sorted(b for b in bs if b >= 0)
    if live:
        phi1[a] = phiD[live[0]]
    fixed[a] = len(live) == 1
print(f'{len(group)} classes, {len(W)} windows, K {K}: {int(fixed.sum())} states with one old partner '
      f'({time.time() - t0:.0f}s)', flush=True)
cert = S.StripCert(0.0, 0.0, phi1.astype(np.float64) / D, np.zeros(K), None, None, None, 'exact')
if NO_CARRY:   # (the carry-over check takes about an hour at K > 10^5)
    ok = False
else:
    try:
        F = S.lean_form(W, sk, cert, denom=D, eta_override=0, max_sweeps=50000)
        ok = bool(S.check_lean_form(W, sk, F))
    except ValueError:
        ok = False
print(f'carried-over phi: exact eta = 0 {ok} ({time.time() - t0:.0f}s)', flush=True)
if ok:
    np.savez_compressed(out.replace('.npz', '_exact.npz'), phiD=phi1, D=D, T=np.zeros(0, dtype=np.int64))
    sys.exit(0)

SEA = None
if os.environ.get('SEA_CLASSES'):   # (2026-12-24, [SG] Q.1) the sea of T inside the product of W: only edges reading T's
    # windows, from every vertex reachable through W; a certificate here is one of the sea only, not of W
    SEA = np.intersect1d(pairwin.class_members([int(r) for r in json.load(open(os.environ['SEA_CLASSES']))]), W)
    print(f'SEA_CLASSES: {len(SEA)} windows of {len(W)}; the certificate covers cycles inside them only', flush=True)
PA = S.build_product_arrays(W, sk, emit=SEA)
BOX = 1e3                            # box on the LP variables (phi, h, C)
BONUS_B, BONUS_ON = None, None
if os.environ.get('BONUS_CLASSES'):
    # (2026-12-12, F.1 / [SR def:kappa]) the modified excess chi + (1/b) 1[window in X], X = BONUS_CLASSES
    # (hex, comma-separated), b = BONUS_SCALE.  The LP is solved in the original units (the slack scales of
    # the eps-interior and PDHG solves are unchanged); the rounding and the exact check get the integer form
    # b chi + 1[X] with phi, h, psi, C scaled by b.  An exact eta = 0 certificate proves the defect cost
    # kappa(X) >= 1/b relative to the rest of the window set.  The symmetries of SYM map windows within
    # their class, so the mask is invariant under them
    bx_ = np.unique(pairwin.canon_table()[[int(x, 16) for x in os.environ['BONUS_CLASSES'].split(',')]])
    BONUS_B = int(os.environ.get('BONUS_SCALE', '1'))
    cl_ = S.edge_window_classes(PA, W)
    BONUS_ON = (PA.kind == 0) & (PA.chi != 127) & np.isin(cl_, bx_)
    print(f'BONUS: chi + 1/{BONUS_B} on {int(BONUS_ON.sum())} of {int(((PA.kind == 0) & (PA.chi != 127)).sum())} '
          f'window edges (classes {",".join(hex(int(x)) for x in bx_)}): eta = 0 proves kappa >= 1/{BONUS_B}', flush=True)
TOP, BOT = S._topbot()
m, n = PA.nedges, PA.nverts
step = PA.kind == 0
term = ~step
gt, gb = TOP[PA.c], BOT[PA.c]
keys_phi = np.unique(np.concatenate([PA.k[step].astype(np.int64) * 16 + gt[step], PA.kk[step].astype(np.int64) * 16 + gb[step]]))
keys_psi = np.unique(np.concatenate([PA.k[term], PA.kk[term]]).astype(np.int64))
if not len(keys_psi):                # a sea has no terminal edges; one dummy key keeps the folding code unchanged
    keys_psi = np.zeros(1, dtype=np.int64)
o_h, o_phi = 2, 2 + n
o_psi = o_phi + len(keys_phi)
nvar = o_psi + len(keys_psi)
colp = lambda a, g: o_phi + np.searchsorted(keys_phi, a.astype(np.int64) * 16 + g)   # noqa: E731
colq = lambda a: o_psi + np.searchsorted(keys_psi, a.astype(np.int64))              # noqa: E731
hasx = step & (PA.chi != 127)
nvar0 = nvar
CPL = None
if os.environ.get('COUPLE_C'):
    if BONUS_B is not None:
        raise SystemExit('COUPLE_C with BONUS_CLASSES is not supported')
    import strip_cpl
    CPL = strip_cpl.coupling_basis(W)
    CPL['lut'] = strip_cpl.window_lut(W)
    o_cu = nvar0
    nvar = nvar0 + CPL['nu']
    print(f'COUPLE_C: {CPL["nu"]} coupling unknowns on {len(W)} windows ({CPL["n_orbits"]} D4 x swap orbits, '
          f'{CPL["n_sub"]} swap/vflip orbits)', flush=True)

    def cpl_wpos(e_):
        return strip_cpl.edge_wpos_lut(PA, CPL['lut'], e_)

    def cpl_edge_values(cW_):
        # c(w) of every edge (0 off window edges), from c on W, in chunks
        out_ = np.zeros(m)
        for i_ in range(0, m, 1 << 26):
            e_ = np.arange(i_, min(m, i_ + (1 << 26)))
            wp_ = cpl_wpos(e_)
            out_[e_] = np.where(wp_ >= 0, cW_[np.maximum(wp_, 0)], 0.0)
        return out_
# LEAN_FOLD=1 (2026-12-13, [WS] E.4): never build the full matrix A (one row per edge, ~6e9 nonzeros at the 165):
# the SYM-folded rows come straight from the product arrays (search/strip_lean_fold.py, checked equal to
# A[rep] @ P by search/strip_lean_fold_test.py).  Needs SYM, SCC_ONLY, EPS3 and FALLBACK=center
LEAN = bool(os.environ.get('LEAN_FOLD'))
if LEAN:
    if not (os.environ.get('SYM') and os.environ.get('SCC_ONLY') and os.environ.get('EPS3')
            and os.environ.get('FALLBACK') == 'center'):
        raise SystemExit('LEAN_FOLD needs SYM=1 SCC_ONLY=1 EPS3=1 FALLBACK=center')
    import strip_lean_fold as LF

    def rhs_edge(e_):
        r_ = np.where(hasx[e_], -PA.chi[e_].astype(np.float64), 0.0)
        if BONUS_B is not None:
            r_ = r_ - np.where(BONUS_ON[e_], 1.0 / BONUS_B, 0.0)
        return r_
e = np.arange(m) if not LEAN else None
rows, cols, vals = ([e, e], [o_h + PA.dst, o_h + PA.src], [np.ones(m), -np.ones(m)]) if not LEAN else ([], [], [])
if not LEAN:
    es = e[step]
    rows += [es, es]
    cols += [colp(PA.kk[step], gb[step]), colp(PA.k[step], gt[step])]
    vals += [-np.ones(len(es)), np.ones(len(es))]
    et = e[term]
    rows += [et, et]
    cols += [colq(PA.kk[term]), colq(PA.k[term])]
    vals += [-np.ones(len(et)), np.ones(len(et))]
    rows.append(np.array([m, m])); cols.append(np.array([o_h + 1, 1])); vals.append(np.array([-1.0, -1.0]))
    if CPL is not None:
        Ue_ = strip_cpl.rows_of(CPL['U'], cpl_wpos(np.arange(m))).tocoo()
        rows.append(Ue_.row); cols.append(o_cu + Ue_.col); vals.append(Ue_.data.astype(np.float64))
        del Ue_
    A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(m + 1, nvar))
    rhs = np.concatenate([np.where(hasx, -PA.chi.astype(np.float64), 0.0), [0.0]])
    if BONUS_B is not None:
        rhs[:m][BONUS_ON] -= 1.0 / BONUS_B
del rows, cols, vals, e
lo, hi = np.full(nvar, -BOX), np.full(nvar, BOX)
lo[o_h] = hi[o_h] = 0.0
lo[0] = hi[0] = 0.0
lo[1], hi[1] = 0.0, np.inf
kk_, gg = keys_phi // 16, keys_phi % 16
fx = np.flatnonzero(fixed[kk_])
lo[o_phi + fx] = hi[o_phi + fx] = phi1[kk_[fx], gg[fx]] / D
cvec = np.zeros(nvar)
cvec[1] = 1.0
if os.environ.get('SKIP_RESTRICTED') or LEAN:  # (it can stall into PDLP for hours; the L1 LP contains it)
    res = type('R', (), dict(status=1, message='skipped', x=None))()
else:
    res = S._linprog(cvec, A, rhs, lo, hi, 'highspy-ipm')
print(f'restricted LP ({len(keys_phi) - len(fx)} free letter potentials): {res.message} ({time.time() - t0:.0f}s)', flush=True)
if res.status != 0 and os.environ.get('FALLBACK', 'l1') == 'center':
    # zero objective, all phi free: IPM without crossover ends near the analytic center of the
    # eta = 0 face; T^ = edges with slack < 1e-9 there (search/strip_center_cert.py)
    lo[o_phi + fx], hi[o_phi + fx] = -BOX, BOX
    hi[1] = BOX
    if os.environ.get('SCC_ONLY'):
        # (2026-12-09) at eta = 0 only cycles constrain phi: keep the rows of edges inside nontrivial
        # strongly connected components of the product (about half of them); the other edges can
        # always be made slack (never in T), the exact check reads cycle means only, and lean_form
        # recomputes h by longest paths
        from scipy.sparse.csgraph import connected_components
        G_ = sp.csr_matrix((np.ones(m), (PA.src, PA.dst)), shape=(n, n))
        _, lab_ = connected_components(G_, directed=True, connection='strong')
        sz_ = np.bincount(lab_)
        keep = np.r_[(lab_[PA.src] == lab_[PA.dst]) & ((sz_[lab_[PA.src]] > 1) | (PA.src == PA.dst)), True]   # self-loops are cycles too
        print(f'  SCC_ONLY: {int(keep.sum()) - 1} of {m} edges on cycles', flush=True)
        # columns no kept row reads: phi at the carried-over value, h at 0 (keeps the Lean constants small)
        if LEAN:
            used = LF.used_columns(PA, keys_phi, keys_psi, o_h, o_phi, o_psi, nvar0, keep[:m])
            if CPL is not None:
                used_u_ = np.zeros(CPL['nu'], dtype=bool)
                for i_ in range(0, m, 1 << 26):
                    e_ = np.arange(i_, min(m, i_ + (1 << 26)))
                    wp_ = cpl_wpos(e_[keep[e_]])
                    used_u_[strip_cpl.rows_of(CPL['U'], np.unique(wp_[wp_ >= 0])).indices] = True
                used = np.r_[used, used_u_]
        else:
            A_c, rhs_c = A[np.flatnonzero(keep)], rhs[keep]
            used = np.zeros(nvar, dtype=bool)
            used[A_c.indices] = True
        unused_phi = np.flatnonzero(~used[o_phi:o_psi])
        lo[o_phi + unused_phi] = hi[o_phi + unused_phi] = phi1[kk_[unused_phi], gg[unused_phi]] / D
        unused_h = np.flatnonzero(~used[o_h:o_h + n])
        lo[o_h + unused_h] = hi[o_h + unused_h] = 0.0
    else:
        keep, A_c, rhs_c = np.ones(m + 1, dtype=bool), A, rhs
    if os.environ.get('SYM'):
        # (2026-12-10) solve on points symmetric under generation swap and vertical flip
        # (search/strip_sym.py): about 4x fewer rows and columns, same tight set
        import strip_sym
        if LEAN:
            A_r, b_r, maps_ = LF.fold(PA, S.skeleton_table(sk), keys_phi, keys_psi, o_h, o_phi, o_psi, nvar0, keep[:m],
                                      rhs_edge, log=lambda m_: print(m_, flush=True))
            info_ = maps_['info']
            nred = nred0 = maps_['nred']
            if CPL is not None:
                # the u columns are already symmetric (constant on swap/vflip orbits): appended as they are
                U_r = strip_cpl.rows_of(CPL['U'], np.r_[cpl_wpos(maps_['rep']), -1])
                A_r = sp.hstack([A_r, U_r.astype(A_r.dtype)], format='csr')
                nred = nred0 + CPL['nu']
                del U_r
            print(f'  SYM (lean): {info_}; folded LP {A_r.nnz} nonzeros, {A_r.indices.dtype}/{A_r.dtype} '
                  f'({time.time() - t0:.0f}s)', flush=True)
        else:
            P_, rep_, info_ = strip_sym.reduce_lp(PA, S.skeleton_table(sk), keys_phi, keys_psi, o_h, o_phi, o_psi,
                                                  nvar0, np.flatnonzero(keep))
            if CPL is not None:
                P_ = sp.block_diag([P_, sp.identity(CPL['nu'])], format='csr')
            info_.pop('erep')
            print(f'  SYM: {info_}', flush=True)
            A_r = (A[rep_] @ P_).tocsr()
            nred = P_.shape[1]
            b_r = rhs[rep_]
        lo_r, hi_r = np.full(nred, -BOX), np.full(nred, BOX)
        lo_r[0] = hi_r[0] = 0.0                       # eta
        lo_r[1], hi_r[1] = 0.0, BOX                   # C
        st_ = [maps_['hcol'][0]] if LEAN else P_[o_h].indices   # h(start) = 0 (the start vertex is its own orbit)
        lo_r[st_] = hi_r[st_] = 0.0
        unused_r = np.ones(nred, dtype=bool)
        unused_r[A_r.indices] = False
        lo_r[unused_r] = hi_r[unused_r] = 0.0
        if os.environ.get('DUMP_LP'):   # (2026-12-11) the folded LP, for offline experiments X.1/X.3/X.5
            sv = lambda M: dict(data=M.data, indices=M.indices, indptr=M.indptr, shape=np.array(M.shape))  # noqa: E731
            Pc = P_.tocsr()
            np.savez(os.environ['DUMP_LP'], **{f'Ar_{a}': b for a, b in sv(A_r).items()},
                     **{f'A_{a}': b for a, b in sv(A).items()}, **{f'P_{a}': b for a, b in sv(Pc).items()},
                     rhs=rhs, rep=rep_, lo_r=lo_r, hi_r=hi_r, lo=lo, hi=hi, keep=keep,
                     checked=step & (PA.chi != 127) & keep[:m], o_h=o_h, o_phi=o_phi, o_psi=o_psi,
                     src=PA.src, dst=PA.dst, kind=PA.kind, k=PA.k, kk=PA.kk, c=PA.c, chi=PA.chi,
                     keys_phi=keys_phi, keys_psi=keys_psi, nverts=n)
            if os.environ.get('DUMP_ONLY'):
                print(f'dumped the folded LP to {os.environ["DUMP_LP"]} ({time.time() - t0:.0f}s)', flush=True)
                sys.exit(0)
        if os.environ.get('SERIES'):
            # (2026-12-11, [ST] prop:series) Fourier-Motzkin elimination of h orbits with one in- or
            # out-row (at most SERIES rows on the other side); the eliminated h are lifted to the
            # midpoint of their interval, which keeps a relative-interior point relative-interior
            import strip_lp_struct
            Pc_ = P_.tocsc()
            first_ = np.where(np.diff(Pc_.indptr) > 0, Pc_.indices[np.minimum(Pc_.indptr[:-1], len(Pc_.indices) - 1)], -1)
            hcol_ = (first_ >= o_h) & (first_ < o_h + n) & ~unused_r
            Rs_, bs_, kc_, el_, _, zr_ = strip_lp_struct.series_reduce(A_r, rhs[rep_], lo_r, hi_r, hcol_, int(os.environ['SERIES']))
            print(f'  SERIES: rows {A_r.shape[0]} -> {Rs_.shape[0]}, h columns eliminated {len(el_)}, '
                  f'{len(zr_)} closed cycles ({time.time() - t0:.0f}s)', flush=True)
            res = S._linprog(np.zeros(Rs_.shape[1]), Rs_, bs_, lo_r[kc_], hi_r[kc_], 'highspy-ipm')
            if res.status == 0:
                res.x = strip_lp_struct.lift(np.asarray(res.x), kc_, el_, nred, lo_r, hi_r)
        elif os.environ.get('EPS3'):
            # (2026-12-11, roadmap S.6c) the three-phase first-order solve (search/strip_eps3.py): a
            # point with T tight and slack >= EPS elsewhere, by PDHG only (no LP of this size in scipy)
            import strip_eps3
            os.environ.setdefault('EPS_INTERIOR', os.environ.get('EPS3_EPS', '1e-4'))
            try:
                xr_, Tf_, info_e = strip_eps3.solve(A_r, b_r, lo_r, hi_r, eps=float(os.environ['EPS_INTERIOR']),
                                                    theta=float(os.environ.get('EPS3_THETA', '100')),
                                                    n1=int(os.environ.get('EPS3_N1', '8192')),
                                                    log=lambda m_: print(m_, flush=True))
            except RuntimeError as e_:
                # (2026-12-19) the stop rule (EPS3_STOP_SLACK) is an answer, not a crash: no certificate, exit 3
                if not str(e_).startswith('eps3 stop'):
                    raise
                print(f'NO ETA = 0 POINT (stop rule): {e_} ({time.time() - t0:.0f}s)', flush=True)
                sys.exit(3)
            print(f'  eps3: {info_e}', flush=True)
            os.environ['EPS_INTERIOR'] = str(info_e.get('eps', os.environ['EPS_INTERIOR']))   # the point's slack scale
            res = type('R', (), dict(status=0, message='eps3', x=xr_, ineqlin=type('I', (), {})()))()
        elif os.environ.get('EPS_INTERIOR'):
            # (2026-12-10, roadmap S.6c) the eps-interior LP: maximize sum s, A_r y + s <= b, 0 <= s <= EPS.
            # Every optimal point has s = EPS off the tight set and 0 on it, so a first-order solver
            # (CENTER_METHOD=pdhg:TOL:MAXIT:v, on the GPU when there is one) identifies T like the centre
            eps_ = float(os.environ['EPS_INTERIOR'])
            mr_ = A_r.shape[0]
            A2_ = sp.hstack([A_r, sp.identity(mr_, format='csr')]).tocsr()
            meth_ = os.environ.get('CENTER_METHOD', 'highspy-ipm')
            print(f'  eps-interior LP: {mr_} rows, eps {eps_:g}, {meth_}', flush=True)
            res = S._linprog(np.r_[np.zeros(nred), -np.ones(mr_)], A2_, rhs[rep_], np.r_[lo_r, np.zeros(mr_)],
                             np.r_[hi_r, np.full(mr_, eps_)], meth_)
            if res.status == 0:
                res.x = np.asarray(res.x)[:nred]
        else:
            res = S._linprog(np.zeros(nred), A_r, rhs[rep_], lo_r, hi_r, 'highspy-ipm')
        if res.status == 0:
            if LEAN:
                xf = LF.expand(maps_, np.asarray(res.x))
                if CPL is not None:
                    xf = np.r_[xf, np.asarray(res.x)[nred0:]]
                used_full = used
            else:
                xf = P_ @ np.asarray(res.x)
                used_full = np.zeros(nvar, dtype=bool)
                used_full[A_c.indices] = True
            xf[~used_full] = 0.5 * (lo + hi)[~used_full]   # the carried-over phi / 0, as without SYM
            res.x = xf
    else:
        res = S._linprog(np.zeros(nvar), A_c, rhs_c, lo, hi, 'highspy-ipm')
    print(f'center LP (eta = 0, zero objective): {res.message} ({time.time() - t0:.0f}s)', flush=True)
    if res.status == 0:
        if LEAN:
            sl_ = LF.edge_slacks(PA, np.asarray(res.x)[:nvar0], keys_phi, keys_psi, o_h, o_phi, o_psi, rhs_edge)
            if CPL is not None:
                sl_ -= cpl_edge_values(CPL['U'] @ np.asarray(res.x)[o_cu:nvar])
        else:
            sl_ = rhs[:m] - (A @ np.asarray(res.x))[:m]      # (no copy of A[:m]: 1.5e9 rows at A3)
        tt_ = float(os.environ['EPS_INTERIOR']) / 2 if os.environ.get('EPS_INTERIOR') else 1e-9
        res.ineqlin.marginals = -np.where(step & (PA.chi != 127) & keep[:m] & (sl_ < tt_), 1.0, 0.0)
        thresh = 0.5
        ss_ = sl_[step & (PA.chi != 127) & keep[:m]]
        print('  slack on checked step edges: counts below 1e-12, 1e-9, 1e-7, 1e-5: %s of %d; min %.2e'
              % ([int((ss_ < t).sum()) for t in (1e-12, 1e-9, 1e-7, 1e-5)], len(ss_), ss_.min()), flush=True)
elif res.status != 0 and os.environ.get('FALLBACK', 'l1') == 'l1':
    # the fixed part is too rigid: free it, but minimize the L1 distance to the carried-over phi
    # (u >= |phi - phi1| on the formerly fixed letter potentials); most stay on the 1/D grid, and the
    # nonzero objective gives informative duals for the tight set
    lo[o_phi + fx], hi[o_phi + fx] = -BOX, BOX
    nf = len(fx)
    o_u = nvar
    r0 = m + 1
    Au = sp.csr_matrix((np.concatenate([np.ones(nf), -np.ones(nf), -np.ones(nf), -np.ones(nf)]),
                        (np.concatenate([np.arange(nf), np.arange(nf), nf + np.arange(nf), nf + np.arange(nf)]),
                         np.concatenate([o_phi + fx, o_u + np.arange(nf), o_phi + fx, o_u + np.arange(nf)]))),
                       shape=(2 * nf, nvar + nf))
    A2 = sp.vstack([sp.hstack([A, sp.csr_matrix((A.shape[0], nf))]), Au]).tocsr()
    v1 = phi1[kk_[fx], gg[fx]] / D
    rhs2 = np.concatenate([rhs, v1, -v1])
    c2 = np.concatenate([np.zeros(nvar), np.ones(nf)])
    lo2, hi2 = np.concatenate([lo, np.zeros(nf)]), np.concatenate([hi, np.full(nf, BOX)])
    res = S._linprog(c2, A2, rhs2, lo2, hi2, 'highspy-ipm')
    dev = res.x[o_u:] if res.x is not None else None
    print(f'L1 LP (eta = 0, phi near the carried-over values): {res.message}; objective {float(dev.sum()) if dev is not None else None}; '
          f'{int((dev > 1e-7).sum()) if dev is not None else -1} of {nf} letter potentials moved ({time.time() - t0:.0f}s)', flush=True)
if res.status != 0 and os.environ.get('BONUS_CLASSES'):
    print(f'BONUS: no eta = 0 point for the modified excess ({res.message}): kappa < 1/{os.environ.get("BONUS_SCALE", "1")} '
          f'on this skeleton ({time.time() - t0:.0f}s)', flush=True)
    sys.exit(2)
if res.status != 0:                  # the full LP (all phi free), eta = 0
    lo[o_phi + fx], hi[o_phi + fx] = -BOX, BOX
    res = S._linprog(cvec, A, rhs, lo, hi, 'highspy-ipm')
    print(f'full LP (eta = 0): {res.message} ({time.time() - t0:.0f}s)', flush=True)
    if res.status != 0:
        sys.exit(1)
    thresh = -1e-7                   # min C has (nearly) zero duals here: take T^ by reduced cost
x = res.x[:nvar]                     # (the L1 LP has extra deviation columns after these)
np.save(out.replace('.npz', '_lpx.npy'), x)
phi = np.zeros((K, 16))
phi[kk_, gg] = x[o_phi:o_psi]
psi = np.zeros(K)
psi[keys_psi] = x[o_psi:nvar0]
hv, Cv, chiv = x[o_h:o_h + n], x[1], PA.chi
if BONUS_B is not None:              # the integer form for the rounding: b chi + 1[X], potentials times b
    phi, psi, hv, Cv = phi * BONUS_B, psi * BONUS_B, hv * BONUS_B, Cv * BONUS_B
    chiv = PA.chi.astype(np.int32)
    hx_ = (PA.kind == 0) & (PA.chi != 127)
    chiv[hx_] = BONUS_B * chiv[hx_] + BONUS_ON[hx_]
    assert not (chiv[hx_] == 127).any(), 'BONUS_SCALE makes a window excess equal to the sentinel 127'
cpl_save = {}
if CPL is not None:
    wpos_ = np.empty(m, dtype=np.int32)
    for i_ in range(0, m, 1 << 26):
        e_ = np.arange(i_, min(m, i_ + (1 << 26)))
        wpos_[e_] = cpl_wpos(e_)
    cpl_save = dict(u=x[o_cu:nvar], wpos=wpos_, cpl_W=CPL['W'], cpl_indptr=CPL['U'].indptr, cpl_indices=CPL['U'].indices,
                    cpl_data=CPL['U'].data)
np.savez_compressed(out, phi=phi, psi=psi, h=hv, dual=-np.asarray(res.ineqlin.marginals)[:m], eta=0.0,
                    C=Cv, src=PA.src, dst=PA.dst, kind=PA.kind, k=PA.k, kk=PA.kk, c=PA.c, chi=chiv, nverts=n, **cpl_save)
del cpl_save
strip_g3_exact.main(out, 'exact', thresh, 25)

"""Independent check of an exact strip certificate on an implicit product ([WS] E.1-E.2, 2026-12-13).

The same check as search/strip_bf_check.py (integer Bellman-Ford from h = 0 over every step edge, no SCC
restriction, no cycle_mean.c, no warm start), but in C over an implicit product (csrc/implicit_bf.c): the
reachable vertices live in a hash table and edges are regenerated from the window bitmap and the skeleton
table on every sweep, so memory is ~32-40 bytes per vertex instead of ~20 bytes per edge plus numpy
temporaries.  OpenMP threads (OMP_NUM_THREADS).

Certificates of search/strip_group_cert.py COUPLE_C=1 (uD: the coupling c(w) D = U[w] @ uD, 2026-12-14) are read
with the uncoupled options (CLASSES.json, DEPTH, CASCADE_CLASSES); here c is expanded on W, checked to sum to
zero on every D4 orbit (rot90 and the reflection i -> -i, computed here), and added to D chi per window.
SKEL_TABLE=x.npz: an explicit automaton; TABLE_FORBID=w TABLE_WORDS='dir/split*.npz': what it may reject, D_w and a loop's words.
H0=x.npz (field h) or raw int64, H0_KEYS=x.key: potentials of the vertex orbits of the certificate's step graph (search/strip_implicit_lp.py edges) to start from instead of 0
(2026-12-26).  Only a hint: the graph is built here as always and every step edge must hold at the end, whatever the start.
usage (coupled certificates: CLASSES.json may be '-', the skeleton comes from the certificate):
       [WORDS=5555,aaaa] [DEPTH=4] [CASCADE_CLASSES=..json [NO_NEST=1]] [BONUS_CLASSES=HEX,... BONUS_SCALE=b] python3 search/strip_bf_implicit.py CLASSES.json CERT_exact.npz [MAX_SWEEPS]"""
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


def binary():
    src = os.path.join(ROOT, 'csrc', 'implicit_bf.c')
    exe = os.path.join(ROOT, 'bin', 'implicit_bf')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        os.makedirs(os.path.dirname(exe), exist_ok=True)
        flags = ['-O3', '-march=native']
        cc = os.environ.get('CC', 'cc')
        try:   # OpenMP: gcc -fopenmp; Apple clang needs libomp (-Xpreprocessor -fopenmp -lomp)
            subprocess.run([cc, *flags, '-fopenmp', '-o', exe, src], check=True, capture_output=True)
        except subprocess.CalledProcessError:
            subprocess.run([cc, *flags, '-Wno-unknown-pragmas', '-o', exe, src], check=True)
            print('implicit_bf built without OpenMP (single thread)', flush=True)
    return exe


def flip_table():
    """The reflection i -> -i of every bit of a window code, built here from pairwin.PAIR."""
    idx = {(i, j, tt): pairwin.bit_index(i, j, tt) for (i, j, tt) in pairwin.PAIR}
    out = np.zeros(pairwin.NCODES, dtype=np.int64)
    codes = np.arange(pairwin.NCODES, dtype=np.int64)
    for (i, j, tt), b in idx.items():
        out |= ((codes >> b) & 1) << idx[(-i, j, tt)]
    return out


def all_period_windows():
    """The pair windows (block of x, block of y = F(x)) that some configuration x may show, for certificates with the coupling in time (field psi, 2026-12-26).  Written here from the
    rule, apart from search/strip_time_lp.py: a cell of y with m live neighbours seen in the block and e unseen ones is alive only if some number in m .. m + e lets it live, dead only if one lets it die."""
    code = np.arange(pairwin.NCODES, dtype=np.int64)
    bit = lambda i, j, t: (code >> pairwin.bit_index(i, j, t)) & 1   # noqa: E731
    good = np.ones(len(code), dtype=bool)
    for i in (-1, 0, 1):
        for j in (-1, 0, 1):
            seen = [(p, q) for p in range(i - 1, i + 2) for q in range(j - 1, j + 2) if (p, q) != (i, j) and abs(p) <= 1 and abs(q) <= 1]
            m, e, me = sum(bit(p, q, 0) for p, q in seen), 8 - len(seen), bit(i, j, 0) == 1
            live = (m <= 3) & (m + e >= 3) | me & (m <= 2) & (m + e >= 2)
            dead = ~((m == 3) & (e == 0) | me & (m == 2) & (e <= 1) | me & (m == 3) & (e == 0))      # 0 or 1 unseen neighbours cannot leave the counts that keep it alive
            good &= np.where(bit(i, j, 1) == 1, live, dead)
    return np.flatnonzero(good)


def write_time_term(out, theta, tab):
    """The coupling in time on 3 x w blocks (field theta, 8^w integers; code: columns in base 8, the oldest first, bit r = row r - 1) for csrc/implicit_bf.c: for every state the last w - 1 columns it has read,
    found by following the table from its start and checked on every transition; returned instead with out=None.  Letters of a row pair (upper row u, lower row l): bits u, l at x, then u, l at F(x)."""
    w = next(i for i in range(4, 9) if 8 ** i == len(theta))
    K, tab = len(tab), np.asarray(tab).astype(np.int64)
    seen, last = np.zeros(K, dtype=bool), np.full((K, w - 1), -1, dtype=np.int64)      # the letters read, the newest last
    seen[0], front = True, [0]
    while front:
        nxt = []
        for k in front:
            for g in range(16):
                t = tab[k, g]
                if t < 0:
                    continue
                v = np.append(last[k, 1:], g)
                if not seen[t]:
                    seen[t], last[t] = True, v
                    nxt.append(int(t))
                else:
                    assert (last[t] == v).all(), 'the states do not know the columns that the term in time reads'
        front = nxt
    assert seen.all(), 'a state that is never reached'
    last = np.maximum(last, 0)                             # columns before the start read as empty: a bounded number of cells at one end, no cycle meets them
    pw = 8 ** np.arange(w - 2, -1, -1)
    cols = lambda b: ((last >> b) & 1) @ pw   # noqa: E731
    code = [cols(0) + 2 * cols(1), 4 * cols(1), cols(2) + 2 * cols(3), 4 * cols(3)]
    if out is None:
        return w, code
    with open(out, 'wb') as fh:
        np.array([w], dtype=np.int64).tofile(fh)
        for c in code:
            c.astype(np.int32).tofile(fh)
        np.asarray(theta, dtype=np.int64).tofile(fh)
    return w


def coupled_weights(z, W, D, K):
    """(2026-12-14) The weights of a coupled certificate (search/strip_coupled_exact.py), from the definitions:
    phiD (K x 16) from keys_phi and XD, and for every window w (indexed by its letters, as WL)
    WX = D chi(w) - D eta + sum_T [gD_T(T w) - gD_T(w)], chi recomputed from the window's centre cell."""
    from fractions import Fraction
    XD = z['XD'].astype(np.int64)
    keys_phi = z['keys_phi'].astype(np.int64)
    nphi = len(keys_phi)
    phiD = np.zeros((K, 16), dtype=np.int64)
    assert keys_phi.max() < K * 16, 'phi keys outside the skeleton'
    phiD.ravel()[keys_phi] = XD[:nphi]
    eta = Fraction(int(z['eta_num']), int(z['eta_den']))
    assert (eta * D).denominator == 1
    Wc = np.asarray(W, dtype=np.int64)
    assert np.array_equal(Wc, z['W'].astype(np.int64)), 'window set differs'
    Wg = z['Wg'].astype(np.int64) if 'Wg' in z.files else Wc
    b0, b1 = pairwin.bit_index(0, 0, 0), pairwin.bit_index(0, 0, 1)
    chi = ((Wc >> b0) & 1) + ((Wc >> b1) & 1) - 1
    wv = chi.astype(object) * D - int(eta * D)
    names = [str(x) for x in z['names']]
    for ti, name in enumerate(names):
        T = pairwin.rot90_table() if name == 'rot' else flip_table() if name == 'flip' else None
        assert T is not None, name
        gT = XD[nphi + ti * len(Wg): nphi + (ti + 1) * len(Wg)].astype(object)
        on = np.isin(Wc, Wg)
        img = T[Wc[on]]
        assert np.isin(img, Wg).all(), 'g support not closed under ' + name
        wv[on] = wv[on] + gT[np.searchsorted(Wg, img)] - gT[np.searchsorted(Wg, Wc[on])]
    if 'psi' in z.files:                                   # psi(block of x) - psi(block of F(x)): sums to 0 over the generations of an oscillator of any period
        psi = z['psi'].astype(np.int64)
        assert psi.shape == (512,)
        blk = [sum(((Wc >> pairwin.bit_index(i, j, t)) & 1) << ((j + 1) + 3 * (i + 1)) for i in (-1, 0, 1) for j in (-1, 0, 1)) for t in (0, 1)]
        wv = wv + psi[blk[0]].astype(object) - psi[blk[1]].astype(object)
        names.append('time')
    big = max(abs(int(x)) for x in wv)
    assert big < (1 << 62) // 4, 'window weights too large for int64'
    WX = np.zeros(1 << 18, dtype=np.int64)
    for code, v in zip(Wc.tolist(), wv.tolist()):
        l, m, r = S.window_letters(code)
        WX[(l << 12) | (m << 6) | r] = int(v)
    return dict(phiD=phiD, WX=WX, eta=eta, names=names)


def d4_orbit_sums_zero(W, cD):
    """(2026-12-14) sum of cD over every orbit of the group generated by rot90 and flip_table() is 0"""
    W = np.asarray(W, dtype=np.int64)
    gens = [np.asarray(pairwin.rot90_table(), dtype=np.int64), flip_table()]
    lab = np.arange(len(W))
    pos = []
    for g in gens:
        j = np.minimum(np.searchsorted(W, g[W]), len(W) - 1)
        assert (W[j] == g[W]).all(), 'window set not D4-closed'
        pos.append(j)
    while True:
        new = lab.copy()
        for j in pos:
            new = np.minimum(new, lab[j])
            np.minimum.at(new, j, lab)
        if (new == lab).all():
            break
        lab = new
    sums = {}
    for l_, v in zip(lab.tolist(), list(cD)):
        sums[l_] = sums.get(l_, 0) + int(v)
    return all(v == 0 for v in sums.values()), len(sums)


def cpl_window_weights(z, W, D):
    """(2026-12-14) WX = D chi(w) + cD(w) of a COUPLE_C certificate (eta = 0)"""
    Wc = np.asarray(W, dtype=np.int64)
    assert np.array_equal(Wc, z['cpl_W'].astype(np.int64)), 'window set differs'
    ip, ix, dv = z['cpl_indptr'], z['cpl_indices'], z['cpl_data']
    uD = [int(x) for x in z['uD'].tolist()]
    cD = [sum(int(dv[q]) * uD[int(ix[q])] for q in range(int(ip[i]), int(ip[i + 1]))) for i in range(len(Wc))]
    ok, norb = d4_orbit_sums_zero(Wc, cD)
    print(f'coupling: c on {len(Wc)} windows; zero sum on all {norb} D4 orbits: {ok}', flush=True)
    if not ok:
        print('NOT_CERTIFIED (the coupling does not cancel under D4)', flush=True)
        sys.exit(1)
    b0, b1 = pairwin.bit_index(0, 0, 0), pairwin.bit_index(0, 0, 1)
    chi = ((Wc >> b0) & 1) + ((Wc >> b1) & 1) - 1
    wv = [int(c_) * D + x for c_, x in zip(chi.tolist(), cD)]
    assert max(abs(v) for v in wv) < (1 << 62) // 4, 'window weights too large for int64'
    WX = np.zeros(1 << 18, dtype=np.int64)
    for code, v in zip(Wc.tolist(), wv):
        l, m, r = S.window_letters(code)
        WX[(l << 12) | (m << 6) | r] = v
    return WX


def with_word_list(F, pattern):
    """F x "none of these words", for tables of the loops with chosen forbidden words (search/strip_words.py); states without a future removed.

    pattern: globs, separated by blanks, of the loops' split*.npz (their field words).  Every word is checked here by strip_table_genuine.ends (a search written
    apart from the one that chose it): on one side of the row pair it has no 1, 2 or 3 further rows, so no configuration reads it."""
    import glob
    from multiprocessing import Pool
    from strip_words_recheck import flip, dead_end
    words = {tuple(int(g) for g in w if g >= 0) for q in pattern.split() for f in glob.glob(q) for z in [np.load(f)] if 'words' in z.files for w in z['words']}
    words = sorted(w for w in words if w)
    reps = sorted({min(w, flip(w)) for w in words})
    with Pool(int(os.environ.get('OMP_NUM_THREADS', '4'))) as p:
        assert all(p.map(dead_end, reps, 1)), 'a forbidden word that can be continued'
    pre = {w[:i] for w in words for i in range(len(w))}      # state: the longest end of what was read that begins a word
    num = {(0, ()): 0}
    todo, rows, bad = [(0, ())], [], set(words)
    for f, u in todo:                                      # grows while it runs
        row = []
        for g in range(16):
            x, r = u + (g,), int(F[f, g])
            if r < 0 or any(x[i:] in bad for i in range(len(x))):
                row.append(-1)
                continue
            while x not in pre:
                x = x[1:]
            if (r, x) not in num:
                num[(r, x)] = len(num)
                todo.append((r, x))
            row.append(num[(r, x)])
        rows.append(row)
    T = np.array(rows, dtype=np.int64)
    while True:
        dead = (T < 0).all(axis=1)
        N = np.where((T >= 0) & dead[np.maximum(T, 0)], -1, T)
        if (N == T).all():
            break
        T = N
    print(f'{len(words)} forbidden words, each checked again: {len(T)} states with D_w, {int(dead.sum())} without a future', flush=True)
    return T


def table_over(tab, F):
    """The state of F under every state of tab, and the number of states reached; tab must refine F and reject exactly what F rejects."""
    over, todo, nchk = np.full(len(tab), -1, dtype=np.int64), np.array([0]), 0
    over[0] = 0
    while len(todo):
        n_, f_ = tab[todo], F[over[todo]]
        live = (n_ >= 0).any(axis=1)                     # a row of -1 only: a numbered state no strip reaches, or a dead end
        assert ((n_ >= 0) | (f_ < 0))[live].all(), 'the table rejects a word that D_w allows'
        assert (live | (f_ < 0).all(axis=1)).all(), 'a reachable state without successors'
        q_, r_ = n_[n_ >= 0], f_[n_ >= 0]
        assert (r_ >= 0).all(), 'the table allows a word that D_w forbids'
        new_ = over[q_] < 0
        over[q_[new_]] = r_[new_]
        assert (over[q_] == r_).all(), 'the table does not refine D_w'
        nchk += len(todo)
        todo = np.unique(q_[new_])
    return over, nchk


def write_h0(out, tab, fh, fk, num=None, scale=1):
    """The potentials of the vertex orbits as (key, h) pairs of the vertices of implicit_bf: the four images of an orbit under the generation swap and the
    vertical flip have the same potential; an orbit's key has its bottom state read upside down.  num: new numbers of the states of tab.  scale: the potentials times this."""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import strip_implicit_lp as L
    import strip_sym as SY
    ss, sv = (np.asarray(x).astype(np.int64) for x in L.phi_space(tab)[:2])
    h, key = np.load(fh)['h'] if fh.endswith('.npz') else np.fromfile(fh, dtype=np.int64), np.fromfile(fk, dtype=np.uint64).astype(np.int64)
    assert len(h) == len(key)
    M = np.int64(0x1FFFFFF)
    num = np.arange(len(tab)) if num is None else np.asarray(num, dtype=np.int64)
    assert (num >= 0).all()
    cs, cf = np.array([SY.swap_col(d) for d in range(64)]), np.array([SY.flip_col(d) for d in range(64)])
    with open(out, 'wb') as f:
        for i in range(0, len(key), 1 << 22):
            q, v = key[i:i + (1 << 22)], scale * h[i:i + (1 << 22)]
            a, b, p, r = q >> 56, (q >> 50) & 63, (q >> 25) & M, q & M
            for a2, b2, p2, r2 in ((a, b, p, r), (cs[a], cs[b], ss[p], ss[r]), (cf[a], cf[b], r, p), (cs[cf[a]], cs[cf[b]], ss[r], ss[p])):
                x = np.empty((len(q), 2), dtype=np.int64)
                x[:, 0] = np.int64(-1 << 62) | (a2 << 56) | (b2 << 50) | (num[p2] << 25) | num[sv[r2]]      # type 3
                x[:, 1] = v
                x.tofile(f)


def main():
    t0 = time.time()
    z = np.load(sys.argv[2])
    coupled = 'XD' in z.files          # (2026-12-14) a coupled certificate of search/strip_coupled_exact.py
    classes = [int(r) for r in (z['classes'] if coupled and sys.argv[1] == '-' else json.load(open(sys.argv[1])))]
    if coupled:
        assert sorted(classes) == sorted(int(c) for c in z['classes']), 'classes differ from the certificate'
        D = int(z['D'])
    else:
        phiD, D = z['phiD'].astype(np.int64), int(z['D'])
    maxsw = int(sys.argv[3]) if len(sys.argv) > 3 else 100000
    timed = 'psi' in z.files                               # all periods: pairs (x, F(x)), nothing that uses F(F(x)) = x
    W = np.intersect1d(pairwin.class_members(classes), all_period_windows() if timed else np.flatnonzero(pairwin.admissible_table()))
    assert not timed or coupled
    if os.environ.get('SECTOR'):                           # a test problem, no statement about all windows: the configurations that show only the windows of this file (.npy)
        W = np.intersect1d(W, np.load(os.environ['SECTOR']))
        print(f'SECTOR: only {len(W)} windows', flush=True)
    depth = int(z['depth']) if coupled else int(os.environ.get('DEPTH', '4'))
    if coupled and len(z['skel_classes']) if 'skel_classes' in z.files else False:
        assert int(z['cascade']), 'only the cascade among the sector skeletons is rebuilt here'
        os.environ['CASCADE_CLASSES'] = os.path.join(tempfile.mkdtemp(), 'skel.json')
        json.dump([int(r) for r in z['skel_classes']], open(os.environ['CASCADE_CLASSES'], 'w'))
        if not int(z['nested']):
            os.environ['NO_NEST'] = '1'
    if coupled and 'words' in z.files and str(z['words']):
        os.environ['WORDS'] = str(z['words'])
    if 'recency' in z.files and str(z['recency']):
        os.environ['RECENCY'] = str(z['recency'])     # (2026-12-19) memory across deaths, as the certificate's
    if 'forbid' in z.files and int(z['forbid']):
        os.environ['FORBID'] = str(int(z['forbid']))
        if 'forbid_split' in z.files and int(z['forbid_split']):
            os.environ['FORBID_SPLIT'] = '1'

    def _forbid(sk_):
        # (2026-12-16) D_w: sound pruning on all windows (search/strip_forbid.py), between skeleton and words
        if not os.environ.get('FORBID'):
            return sk_
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from strip_forbid import forbid_factor
        return S.product_skeleton(sk_, forbid_factor(int(os.environ['FORBID'])))
    if os.environ.get('SKEL_TABLE'):
        # (2026-12-25) an explicit automaton (search/strip_split.py).  Sound if it rejects only words that no configuration has:
        # its states must lie over D_w's, rebuilt here from its definition, and it may reject only where D_w does
        tab = np.load(os.environ['SKEL_TABLE'])['tab'].astype(np.int64)
        assert ((tab >= -1) & (tab < len(tab))).all()
        F = np.zeros((1, 16), dtype=np.int64)
        if os.environ.get('TABLE_FORBID'):               # the D_w under this table, where the certificate's own field is wrong
            os.environ['FORBID'] = os.environ['TABLE_FORBID']
        if os.environ.get('FORBID'):
            sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
            from strip_forbid import forbid_factor
            F = np.asarray(S.skeleton_table(forbid_factor(int(os.environ['FORBID'])))).astype(np.int64)
        if os.environ.get('TABLE_WORDS'):
            F = with_word_list(F, os.environ['TABLE_WORDS'])
        over, nchk = table_over(tab, F)
        print(f'SKEL_TABLE: {len(tab)} states, {nchk} reachable; it refines D_{os.environ.get("FORBID", "-")}{" x the words" if os.environ.get("TABLE_WORDS") else ""} and rejects exactly what that rejects', flush=True)
        sk = None
    elif os.environ.get('CASCADE_CLASSES'):
        # (2026-12-14) the cascade skeleton of search/strip_cascade_skel.py, rebuilt from its definition
        # (the classes of CASCADE_CLASSES at depths 1..DEPTH, nested total restarts), as in
        # search/strip_group_cert.py; total, so no window is rejected by the skeleton
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from strip_cascade_skel import cascade_skeleton
        Wsk = np.intersect1d(pairwin.class_members([int(r) for r in json.load(open(os.environ['CASCADE_CLASSES']))]),
                             np.flatnonzero(pairwin.admissible_table()))
        sk = S.with_words_env(_forbid(cascade_skeleton(Wsk, W, depth, nested=not os.environ.get('NO_NEST'))))
    else:
        sk = S.with_words_env(_forbid(S.product_skeleton(S.extension_skeleton(W, depth, 'up'),
                                                         S.extension_skeleton(W, depth, 'down'))))
    if sk is not None:
        tab = S.skeleton_table(sk)
    if coupled:
        wx = coupled_weights(z, W, D, tab.shape[0])
        phiD = wx.pop('phiD')
    assert tab.shape[0] == phiD.shape[0], (tab.shape, phiD.shape)
    print(f'{len(classes)} classes, {len(W)} windows, depth {depth}, K {tab.shape[0]}, D {D} ({time.time() - t0:.0f}s)',
          flush=True)
    wl = np.zeros(1 << 18, dtype=np.uint8)
    for code in map(int, W):
        l, m, r = S.window_letters(code)
        wl[(l << 12) | (m << 6) | r] = 1
    extra = []
    WXc = cpl_window_weights(z, W, D) if (not coupled and 'uD' in z.files) else None
    if os.environ.get('SEA_CLASSES'):
        # (2026-12-25) a certificate for the steps that read windows of these classes only, from every vertex reachable through
        # all windows (search/strip_group_cert.py SEA_CLASSES): the other steps get weight -2^55, below -max h, so they never
        # raise a potential, and a fixed point still means that every step of the sea holds exactly
        assert WXc is not None and not os.environ.get('BONUS_CLASSES')
        sea = np.intersect1d(pairwin.class_members([int(r) for r in json.load(open(os.environ['SEA_CLASSES']))]), W)
        off = np.setdiff1d(W, sea)
        for code in map(int, off):
            l, m, r = S.window_letters(code)
            WXc[(l << 12) | (m << 6) | r] = -(1 << 55)
        print(f'SEA: {len(sea)} of {len(W)} windows are checked; the statement covers cycles that read only these', flush=True)
    with tempfile.TemporaryDirectory(dir=os.environ.get('TMPDIR')) as td:
        fw, ft, fp, fb = (os.path.join(td, x) for x in ('wl.bin', 'tab.bin', 'phi.bin', 'bx.bin'))
        wl.tofile(fw)
        with open(ft, 'wb') as fh:
            np.array([tab.shape[0]], dtype=np.int32).tofile(fh)
            tab.astype(np.int32).tofile(fh)
        with open(fp, 'wb') as fh:
            np.array([D], dtype=np.int64).tofile(fh)
            phiD.astype(np.int64).tofile(fh)
        if os.environ.get('BONUS_CLASSES'):
            b = int(os.environ.get('BONUS_SCALE', '1'))
            bx = np.unique(pairwin.canon_table()[[int(x, 16) for x in os.environ['BONUS_CLASSES'].split(',')]])
            canon = pairwin.canon_table()
            bmap = np.zeros(1 << 18, dtype=np.uint8)
            for code in map(int, W):
                if canon[code] in bx:
                    l, m, r = S.window_letters(code)
                    bmap[(l << 12) | (m << 6) | r] = 1
            bmap.tofile(fb)
            extra = [fb, str(b)]
            print(f'BONUS: b chi + 1 on {int(bmap.sum())} windows (scale {b}; classes {",".join(hex(int(x)) for x in bx)})',
                  flush=True)
        env = dict(os.environ)
        if WXc is not None:
            assert not extra, 'COUPLE_C with BONUS is not supported'
            fx = os.path.join(td, 'wx.bin')
            WXc.tofile(fx)
            env['IMPLICIT_WX'] = fx
            print(f'COUPLE_C: per-window weights D chi + D c on {len(W)} windows (eta 0)', flush=True)
        if coupled:
            fx = os.path.join(td, 'wx.bin')
            wx['WX'].tofile(fx)
            env['IMPLICIT_WX'] = fx
            print(f'coupled: per-window weights on {len(W)} windows (eta {wx["eta"]}, coupling {wx["names"]})', flush=True)
        if coupled and 'theta' in z.files:
            assert timed and int(np.abs(z['theta']).max()) < 1 << 58
            env['IMPLICIT_TIME'] = os.path.join(td, 'time.bin')
            print(f'coupling in time on 3 x {write_time_term(env["IMPLICIT_TIME"], z["theta"], tab)} blocks', flush=True)
        if os.environ.get('H0'):
            env['IMPLICIT_H0'] = os.path.join(td, 'h0.bin')
            write_h0(env['IMPLICIT_H0'], tab, os.environ['H0'], os.environ['H0_KEYS'])
        p = subprocess.run([binary(), fw, ft, fp, str(maxsw), *extra], capture_output=False, text=True, env=env)
    print(f'implicit_bf exit {p.returncode} ({time.time() - t0:.0f}s)', flush=True)
    sys.exit(p.returncode)


if __name__ == '__main__':
    main()
